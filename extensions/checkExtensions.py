"""Recheck the process and spatial extensions after running the archive's rerun.py."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile
import re

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="directory containing rerun.py")
parser.add_argument("--objects", type=Path, help="a replay-*/objects directory")
parser.add_argument("--packages", type=Path, help="the nine pinned Lake packages")
args = parser.parse_args()
project = args.project.resolve()
base = project / "Lean"
packages = (args.packages or base / ".lake/packages").resolve()
if args.objects:
    compiled = args.objects.resolve()
else:
    choices = [p for p in project.glob("replay-*/objects") if (p / "JumpUniformTheorem.olean").is_file()]
    if len(choices) != 1:
        sys.exit("Specify the built project folder with --objects path/to/replay-.../objects")
    compiled = choices[0]
if not (compiled / "JumpUniformTheorem.olean").is_file():
    sys.exit("Compile the project with rerun.py first.")
deps = json.loads((base / "lake-manifest.json").read_text())["packages"]
if not any(d["name"] == "mathlib" and d["rev"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" for d in deps):
    sys.exit("Unexpected Mathlib revision")
paths = [compiled] + [packages / d["name"] / ".lake/build/lib/lean" for d in reversed(deps)]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="2")
version = subprocess.check_output(["lean","--version"], cwd=base, env=env, text=True).strip()
if "version 4.36.0," not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
    sys.exit("Unexpected Lean toolchain: " + version)
print(version, flush=True)

names=["spaceInc_measurable","spaceCount_integrable","spaceInc_compact_moment","space_exp_tail","space_no_change","spatial_grid_deficit","spatial_grid_bound","uniform_spatial_lower_tail","uniform_spatial_mean_lower","uniform_spatial_result","uniform_spatial_asymptotic_fixed","uniform_spatial_asymptotic","uniform_spatial_asymptotic_all","uniform_spatial_asymptotic_result","spaceInc_height","slope_mem_of_spaceInc_jump","uniform_spatial_dense","uniform_spatial_dense_result","uniform_jump_theorem","uniform_spatial_jump_mono","uniform_spatial_dyadic_fixed","uniform_spatial_dyadic","uniform_spatial_loglog"]
modules=['AnnalsCheck','SpatialLemmas','SpatialGrid','SpatialLower','SpatialAsymptotic','SpatialDensity','SpatialDyadic','SpatialAudit']
with tempfile.TemporaryDirectory(prefix='jump-extensions-',dir=project) as dest:
    env['LEAN_PATH'] = dest + os.pathsep + env['LEAN_PATH']
    for mod in modules:
        print("===== "+mod+".lean =====",flush=True)
        obj=str(Path(dest)/(mod+'.olean'))
        result = subprocess.run(["lean","--root="+str(here),"-o",obj,str(here / (mod+'.lean'))],
                    cwd=base,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,end="",flush=True)
        if result.returncode or "warning:" in result.stdout:
            sys.exit("compile failed or warning in "+mod)
        if mod=='SpatialAudit':
            for name in ['KpzJumpAudit.FiniteLPP.'+n for n in names]+['UniformJumpsReview.direction_jumps_isolated']:
                row=re.search(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",result.stdout)
                if not row or {x.strip() for x in row.group(1).split(',')} != {"propext","Classical.choice","Quot.sound"}:
                    sys.exit("unexpected axiom output at "+name)
        print('leanchecker --verbose '+mod,flush=True)
        subprocess.run(['leanchecker','--verbose',mod],cwd=base,env=env,check=True)
        print('OK: '+mod+' compiled and replayed',flush=True)
print('OK: all 8 modules and all 24 axiom sets verified. Imports supplied by the specified build.')

