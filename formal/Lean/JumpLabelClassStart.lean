import JumpBirthLabelIntervals
import Mathlib.Data.Finset.Max

noncomputable section
open Classical Finset
namespace KpzJumpAudit

def labelStart (L : ℤ→ℕ×ℤ) (x : ℤ) : Prop := L (x-1)≠L x

/-- For an interval-valued label map with bounded displacement, every
surviving label has a unique leftmost terminal in its reachable cone. -/
theorem label_class_start (L : ℤ→ℕ×ℤ) (n : ℕ)
    (hb : ∀ x,(L x).2≤x ∧ x≤(L x).2+n)
    (hi : ∀ x y z : ℤ,x≤y→y≤z→L x=L z→L x=L y)
    (j : ℕ) (w : ℤ) :
    (∃ x,L x=(j,w)) ↔ ∃! x : ℤ,x∈Finset.Icc w (w+n) ∧ L x=(j,w) ∧ labelStart L x := by
  constructor
  · rintro ⟨x,hx⟩
    let S := (Finset.Icc w (w+n)).filter (fun t=>L t=(j,w))
    have hs : x∈S := by
      have H := hb x
      rw [hx] at H
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr H,hx⟩
    let z := S.min' ⟨x,hs⟩
    obtain ⟨hz,hza⟩ := Finset.mem_filter.mp (Finset.min'_mem S ⟨x,hs⟩)
    change z∈Finset.Icc w (w+n) at hz
    change L z=(j,w) at hza
    have hstart : labelStart L z := by
      intro he
      have he' : L (z-1)=(j,w) := he.trans hza
      have H := hb (z-1)
      rw [he'] at H
      have hm : z-1∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr H,he'⟩
      have hmin := Finset.min'_le S (z-1) hm
      omega
    refine ⟨z,⟨hz,hza,hstart⟩,?_⟩
    rintro v ⟨hv,hva,hvs⟩
    rcases lt_trichotomy v z with h|h|h
    · exact False.elim (hstart ((hi v (z-1) z (by omega) (by omega) (hva.trans hza.symm)).symm.trans (hva.trans hza.symm)))
    · exact h
    · exact False.elim (hvs ((hi z (v-1) v (by omega) (by omega) (hza.trans hva.symm)).symm.trans (hza.trans hva.symm)))
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx.2.1⟩

#print axioms label_class_start
end KpzJumpAudit
