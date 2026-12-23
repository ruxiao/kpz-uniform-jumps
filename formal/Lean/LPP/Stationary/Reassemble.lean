module

public import LPP.Stationary.SideMean
public import LPP.Stationary.OutputGraph
public import LPP.Stationary.Translation
import Mathlib.Tactic.Linarith

/-! # Reassembling the one-row comparison, pp. 32–34 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary.Coupling
open Segments

variable {m r i j : ℤ} {ω : Environment} {p q C : ℝ} {φ : ℝ → ℝ} {s : ℕ}

def piece (φ : ℝ → ℝ) (C p q : ℝ) (m r : ℤ) (s : ℕ) (i j : ℤ) (ω : Environment) :=
  segmentTravel φ C (translate (0,m) ω) (line p q ω m) s i j r

def graphOutput (p q : ℝ) (m r : ℤ) (s : ℕ) (i : ℤ) (ω : Environment) :=
  response p q ω m r s i ∘ graph (base p q ω m r) (ω (r-1,m)+1)

theorem graph_prefix (hw : ∀ x, ω x ∈ Icc (0 : ℝ) 1)
    (φ : ℝ → ℝ) (C p q : ℝ) (m r : ℤ) (s : ℕ) (i j : ℤ) :
    travel φ C (graphOutput p q m r s i ω) (graphOutput p q m r s j ω)
      (line p q ω m r) (line p q ω m r + (ω (r,0)+1)) =
      extra φ C p q m (r+1) r s i j ω := by
  let a := line p q ω m r
  let b := a + (ω (r,0)+1)
  let f : ℝ → ℝ := fun x => x + 1
  have hab : a ≤ b := le_add_of_nonneg_right (by linarith [(hw (r,0)).1])
  have he (k : ℤ) : EqOn (graphOutput p q m r s k ω)
      (upright p q m (r+1) s k ω ∘ f) (Icc a b) := by
    intro x hx
    have hc := pair_join (line p q ω (m+1)) (fun l => ω (l,m)) (line p q ω m) r
      (x - line p q ω m r) (sub_nonneg.mpr hx.1)
    rw [show line p q ω m r + 1 + (x - line p q ω m r) = x+1 by ring,
      show line p q ω m r + (x - line p q ω m r) = x by ring] at hc
    simp only [graphOutput, upright, response, coupledInput, Function.comp_apply,
      base, graph, Segments.up, f, add_sub_cancel_right, hc]
  rw [travel_congr hab (he i) (he j), travel_reparam_of_continuous hab
    (show Continuous f by unfold f; fun_prop) (show Monotone f from
      fun _ _ h => add_le_add h le_rfl)]
  simp only [extra, f, b, a, add_sub_cancel_right]
  rw [show line p q ω m r + (ω (r,0)+1) + 1 =
    line p q ω m r + 1 + (ω (r,0)+1) by ring]

theorem graph_main (hm : m < 0) (ho : Optimal p q ω) (hw : ∀ x, ω x ∈ Icc (0 : ℝ) 1)
    (ha : Optimal p q (permute (insertPerm hm r) ω))
    (hgap : line p q ω (m+1) r ≤ line p q ω (m+1) (r-1)+1)
    (φ : ℝ → ℝ) (C : ℝ) (s : ℕ) (i j : ℤ) :
    travel φ C (graphOutput p q m r s i ω) (graphOutput p q m r s j ω)
      (line p q ω m r + (ω (r,0)+1)) (base p q ω m r + (ω (r,0)+1)) =
      piece φ C p q (m+1) r (s+1) i j (permute (insertPerm hm r) ω) := by
  let η := permute (insertPerm hm r) ω
  let f := raised (line p q ω m r) (ω (r,0))
  have hη : line p q η (m+1) = line p q ω (m+1) :=
    previous_input ha ho (fun v hv hv' => insert_fixed hm r ω v hv' hv.ne')
  have hmono : Monotone f := fun _ _ h => add_le_add (max_le_max h le_rfl) le_rfl
  have him := raised_image (line_step hm ho) (r := r) (hw (r,m)).1 hgap (ω (r,0))
  have he (k : ℤ) : graphOutput p q m r s k ω ∘ f =
      fun x => output (translate (0,m+1) η) (segment (line p q ω (m+1)) r x) (s+1) k :=
    funext fun x => output_after hm ho hw r x s k
  change _ = piece φ C p q (m+1) r (s+1) i j η
  unfold piece segmentTravel
  rw [hη]
  have ht := travel_reparam (φ := φ) (C := C) (I := graphOutput p q m r s i ω)
    (J := graphOutput p q m r s j ω) hgap hmono him
  rw [he,he] at ht
  exact ht.symm

theorem decompose (hm : m < 0) (ho : Optimal p q ω) (hw : ∀ x, ω x ∈ Icc (0 : ℝ) 1)
    (ha : Optimal p q (permute (insertPerm hm r) ω))
    (hgap : line p q ω (m+1) r ≤ line p q ω (m+1) (r-1)+1)
    (φ : ℝ → ℝ) (C : ℝ) (s : ℕ) (i j : ℤ) :
    rowBalance φ C p q m r s i j ω =
      extra φ C p q m (r+1) r s i j ω +
      piece φ C p q (m+1) r (s+1) i j (permute (insertPerm hm r) ω)
      - piece φ C p q m r s i j ω - extra φ C p q m r r s i j ω := by
  have he : base p q ω m r + (ω (r-1,m)+1) = line p q ω m (r-1)+1 :=
    (row_prev (line_step hm ho) r).symm
  have hf (k : ℤ) :
      response p q ω m r s k ∘ flat (base p q ω m r + (ω (r-1,m)+1)) =
      fun x => output (translate (0,m) ω) (segment (line p q ω m) r x) s k := by
    funext x
    simp only [response, Function.comp_apply, coupledInput, flat, base]
    rw [pair_flat (line_step hm ho)]
  rw [← graph_prefix hw, ← graph_main hm ho hw ha hgap]
  unfold rowBalance travelBalance graphOutput
  rw [hf,hf,he]
  rfl

end LPP.Stationary.Coupling
