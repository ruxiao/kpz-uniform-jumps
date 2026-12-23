import JumpCellHigh

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def gridBlock (N l m : ℕ) (j : ℕ) (P : Segment N → Prop) (a : Segment N) : Prop :=
  P a ∧ l+j*(m+1)≤Seg.startPos a ∧ Seg.startPos a≤l+j*(m+1)+m

theorem segEvent_grid_bound (N l m J : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (b d H R : ℝ) (P : Segment N → Prop)
    (hp : ∀ a,P a → l≤Seg.startPos a ∧ Seg.startPos a<l+J*(m+1))
    (hblock : ∀ j : Fin J, (Measure.infinitePi (fun _ : Site N => μ)).real
      (segEvent N (gridBlock N l m j.val P) b d H)≤R) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d H)≤J*R := by
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let E (j : Fin J) := segEvent N (gridBlock N l m j.val P) b d H
  have hsub : segEvent N P b d H⊆ ⋃ j,E j := by
    rintro x ⟨a,ha,hs⟩
    obtain ⟨hl,hr⟩ := hp a ha
    let q := (Seg.startPos a-l)/(m+1)
    have hq : q<J := (Nat.div_lt_iff_lt_mul (by omega : 0<m+1)).mpr (by omega)
    let j : Fin J := ⟨q,hq⟩
    have hd := Nat.div_add_mod (Seg.startPos a-l) (m+1)
    rw [Nat.mul_comm] at hd
    have hm := Nat.mod_lt (Seg.startPos a-l) (by omega : 0<m+1)
    apply mem_iUnion.mpr
    refine ⟨j,a,⟨ha,?_,?_⟩,hs⟩
    · change l+q*(m+1)≤Seg.startPos a
      change q*(m+1)+(Seg.startPos a-l)%(m+1)=Seg.startPos a-l at hd
      omega
    · change Seg.startPos a≤l+q*(m+1)+m
      change q*(m+1)+(Seg.startPos a-l)%(m+1)=Seg.startPos a-l at hd
      omega
  refine (measureReal_mono (μ := M) hsub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  exact (Finset.sum_le_sum (fun j _ => hblock j)).trans_eq (by simp)

#print axioms segEvent_grid_bound
end KpzJumpAudit.FiniteLPP
