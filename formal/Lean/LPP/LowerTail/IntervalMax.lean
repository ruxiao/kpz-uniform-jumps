module

public import LPP.LowerTail.Slabs
public import LPP.LowerTail.SlabCover
import Mathlib.Tactic.Linarith

/-! # The maximal inequality for an interval of starts (3.18) -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {p P V z : ℝ}

/-- The probability of success from one of the N+1 consecutive columns
beginning at d, in the slab of height m. The constant is uniform up to P. -/
theorem start_interval_bound (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hpP : p ≤ P)
    {hm : 0 < m} (hV : costScale μ p hm ≤ V) (hz : 1 ≤ z) (N : ℕ) (d : Site) :
    (iid μ).real (slabTest p (price μ p) hm N (z*V) d) ≤
      (8 * testScale μ P ^ 2) * (1/z + ((N:ℝ)+1)/(z^2 * widthAt μ p hm V)) :=
  slabTest_cover_scale hm (widthAt_pos hμ hp hV)
    (by linarith only [testScale_lower hμ P] : 1 ≤ testScale μ P) hz
    (fun _ hK hz' => slab_block_bound hμ hp hpP hV hK hz') N d

theorem mem_slabTest_iff (p q : ℝ) (hm : 0 < m) (N : ℕ) (Z : ℝ) (d : Site)
    (ω : Site → ℝ) :
    ω ∈ slabTest p q hm N Z d ↔
      ∃ i ∈ Icc d.1 (d.1 + (N : ℤ)), Z < freeScore p q hm (translate (i,d.2) ω) := by
  have he (i : ℕ) : translate (i,0) (translate d ω) = translate (d.1+i,d.2) ω := by
    have h : ((i,0) : Site) + d = (d.1 + i,d.2) := by ext <;> simp [add_comm]
    funext v
    simp only [translate, add_assoc, h]
  change Z < freeStartMax p q hm N (translate d ω) ↔ _
  constructor
  · intro h
    obtain ⟨i,hi,hi'⟩ := freeStartMax_attained p q hm N (translate d ω)
    rw [hi', he] at h
    exact ⟨d.1 + i, ⟨by omega,by omega⟩,h⟩
  · rintro ⟨i,⟨hl,hu⟩,hi⟩
    have hv := freeScore_le_freeStartMax p q hm
      (show (i-d.1).toNat ≤ N by omega) (translate d ω)
    rw [he, show d.1 + ((i-d.1).toNat : ℤ) = i by omega] at hv
    exact hi.trans_le hv

/-- Formula (3.18) for an arbitrary integer interval and arbitrary bottom row. -/
theorem interval_max (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hpP : p ≤ P)
    {hm : 0 < m} (hV : costScale μ p hm ≤ V) (hz : 1 ≤ z) (N : ℕ) (d : Site) :
    (iid μ).real {ω | ∃ i ∈ Icc d.1 (d.1 + (N : ℤ)),
      z*V < freeScore p (price μ p) hm (translate (i,d.2) ω)} ≤
      (8 * testScale μ P ^ 2) * (1/z + ((N:ℝ)+1)/(z^2 * widthAt μ p hm V)) := by
  refine le_trans (le_of_eq (congrArg (iid μ).real ?_)) (start_interval_bound hμ hp hpP hV hz N d)
  exact Set.ext fun ω => (mem_slabTest_iff ..).symm

end LPP.LowerTail
