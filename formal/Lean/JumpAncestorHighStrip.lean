import JumpHarrisMixedLoss
import Mathlib.Combinatorics.Pigeonhole

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Actual winning paths with a lower total score must have a high slice.
Allows a nonuniform integer partition, including floor/ceiling lengths. -/
theorem Seg.exists_high_slice {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (k : ℕ) (hk : 0<k) (t : ℕ→ℕ) (ht0 : t 0=0) (htk : t k=Seg.len a)
    (ht : Monotone t) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (loss : ℕ→ℝ)
    (hscore : -(∑ j∈Finset.range k,loss j)≤prefixScore (Seg.env a ω) b d p (Seg.len a)) :
    ∃ j : Fin k, -loss j.val≤
      Seg.score (Seg.subSegment a p (t j.val) (t (j.val+1)) (ht (by omega)) (by
        rw [←htk]; exact ht j.isLt)) ω b d := by
  by_contra! H
  let F := fun j=>prefixScore (Seg.env a ω) b d p (t j)
  have h0 : F 0=0 := by simp [F,ht0,prefix_zero]
  have hdi (j : ℕ) (hj : j<k) : F (j+1)-F j < -loss j := by
    have h := Seg.subSegment_score_ge a p (t j) (t (j+1)) (ht (by omega))
      (by rw [←htk];exact ht (by omega : j+1≤k)) ω b d
    exact h.trans_lt (H ⟨j,hj⟩)
  have hsum : ∀ j≤k, F j≤ -(∑ i∈Finset.range j,loss i) := by
    intro j hj
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have h := hdi j (by omega)
      have h' := ih (by omega)
      linarith
  let j := k-1
  have hj : j<k := by unfold j;omega
  have hjk : j+1=k := by unfold j;omega
  have h' : F k< -(∑ i∈Finset.range k,loss i) := by
    have h := hdi j hj
    have hs := hsum j hj.le
    rw [←hjk,Finset.sum_range_succ]
    linarith
  change prefixScore (Seg.env a ω) b d p (t k)<_ at h'
  rw [htk] at h'
  linarith

/-- Exact pigeonhole step in §17. With at most C*l^9 strip/window bins
and at least l^10 ancestors, one bin contains floor(l/C) ancestors. -/
theorem ancestor_bin_pigeonhole {J B : Type*} [DecidableEq J] [DecidableEq B]
    (S : Finset J) (Bins : Finset B) (f : J→B) (hf : ∀ j∈S,f j∈Bins)
    (l C : ℕ) (hl : 0<l) (hC : 0<C) (hne : Bins.Nonempty)
    (hS : l^10≤S.card) (hB : Bins.card≤C*l^9) :
    ∃ b∈Bins, l/C ≤ (S.filter fun j=>f j=b).card := by
  apply Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hf hne
  have hdiv : C*(l/C)≤l := Nat.mul_div_le l C
  calc
    Bins.card*(l/C) ≤ (C*l^9)*(l/C) := Nat.mul_le_mul_right _ hB
    _ = l^9*(C*(l/C)) := by ring
    _ ≤ l^9*l := Nat.mul_le_mul_left _ hdiv
    _ = l^10 := by ring
    _ ≤ S.card := hS

#print axioms Seg.exists_high_slice
#print axioms ancestor_bin_pigeonhole
end KpzJumpAudit.FiniteLPP
