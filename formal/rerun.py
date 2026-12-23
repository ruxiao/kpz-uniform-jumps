"""Rebuild this source snapshot in a new local directory, respecting the DAG.

Run Python 3.10+ after obtaining the pinned dependency cache. No pre-existing
project objects are used. Only Lean's sysroot and the nine manifest packages
supplement the fresh object directory.
"""
import argparse
import concurrent.futures
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

os.umask(0o077)
root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--packages", type=Path, default=root / "Lean/.lake/packages",
                    help="directory of already built, pinned third-party packages")
parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
parser.add_argument("--fresh", action="store_true",
                    help="also replay the main entry with leanchecker --fresh")
args = parser.parse_args()
packages = args.packages.resolve()

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

for line in Path("SHA256SUMS").read_text().splitlines():
    h, n = line.split("  ", 1)
    if digest(Path(n)) != h:
        raise SystemExit(f"Hash mismatch {n}")
modules = json.loads(Path("modules.json").read_text())
order = Path("order.txt").read_text().splitlines()
if order != list(modules):
    raise SystemExit("Unexpected module list or ordering")
os.chdir(root / "Lean")
deps = json.loads(Path("lake-manifest.json").read_text())["packages"]
if not any(d["name"] == "mathlib" and d["rev"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" for d in deps):
    raise SystemExit("Unexpected Mathlib revision")
third_party = [packages / d["name"] / ".lake/build/lib/lean" for d in reversed(deps)]
for p in third_party:
    if not p.parents[3].is_dir() or (p.parents[3].name == "mathlib" and not p.is_dir()):
        raise SystemExit(f"Prepare the pinned dependencies first. Missing {p}")
env = dict(os.environ, LEAN_NUM_THREADS="2")
env.pop("LEAN_PATH", None)
v = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
if "version 4.36.0," not in v or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in v:
    raise SystemExit(v)
dest = Path(tempfile.mkdtemp(prefix="replay-", dir=root))
cache = dest / "objects"
cache.mkdir()
env["LEAN_PATH"] = os.pathsep.join(map(str, [cache] + third_party))
print(v, dest, flush=True)
seen = set()
graph = graphlib.TopologicalSorter()
for m in order:
    r = modules[m]
    if not set(r["deps"]) <= seen or digest(Path(m.replace(".", "/") + ".lean")) != r["source"]:
        raise SystemExit(f"Check source or dependency order for {m}")
    graph.add(m, *r["deps"])
    seen.add(m)
graph.add("VisitorAudit", "JumpUniformCharacteristicVisitor")
graph.add("TheoremAudit", "JumpUniformTheorem")
graph.prepare()
allowed = {"choice", "propext", "Classical.choice", "Quot.sound", ""}

def build(m):
    stem = m.replace(".", "/")
    out = cache / (stem + ".olean")
    out.parent.mkdir(exist_ok=True, parents=True)
    log = dest / (m + ".log")
    with log.open("xb") as f:
        rc = subprocess.run(["lean", "-j2", "-s", "65536", "-o", str(out), stem + ".lean"],
                            env=env, stdout=f, stderr=subprocess.STDOUT).returncode
    t = log.read_text()
    if rc or not out.is_file() or not out.stat().st_size or "sorryAx" in t or "declaration uses" in t:
        raise RuntimeError(f"Failed {m}. See {log}")
    axioms = set()
    for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", t):
        axioms.update(x.strip() for x in block.split(",") if x.strip())
    if axioms - allowed:
        raise RuntimeError(f"Unexpected axioms in {m}  {axioms - allowed}")
    if m in ("JumpUniformTheorem", "VisitorAudit", "TheoremAudit") and not axioms:
        raise RuntimeError(f"Missing audit for {m}")
    return dict(exit=rc, source=digest(Path(stem + ".lean")), olean=digest(out),
                log=digest(log), axioms=sorted(axioms))

receipts = {}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    pending = {}
    while graph.is_active():
        for name in graph.get_ready():
            pending[pool.submit(build, name)] = name
        done, _ = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
        for fut in done:
            name = pending.pop(fut)
            receipts[name] = fut.result()
            graph.done(name)
            print(len(receipts), name, flush=True)
(dest / "results.json").write_text(json.dumps(receipts, indent=2, sort_keys=True) + "\n")
if args.fresh:
    log = dest / "JumpUniformTheorem.fresh.log"
    with log.open("xb") as f:
        rc = subprocess.run(["leanchecker", "--fresh", "-v", "JumpUniformTheorem"],
                            env=env, stdout=f, stderr=subprocess.STDOUT).returncode
    (dest / "JumpUniformTheorem.fresh.exit").write_text(str(rc) + "\n")
    if rc:
        raise SystemExit(f"Fresh replay failed. See {log}")
print("Verified", len(modules), "modules, VisitorAudit and TheoremAudit", flush=True)
