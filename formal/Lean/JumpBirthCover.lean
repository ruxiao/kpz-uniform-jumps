import JumpBirthLocal

noncomputable section
open Classical
namespace KpzJumpAudit.FiniteLPP

/-- Select a largest local radius. Its central half takes the local
budget and the two remaining families fit to either side of its central
quarter. No regularity in the dependence of the radius on the slope
is needed. -/
theorem birth_finite_cover {J : Type*} (x R w : J → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ i, 0 < R i)
    (hloc : ∀ (i : J) (t : Finset J),
      (∀ j ∈ t, |x j - x i| ≤ R i / 2) → ∑ j ∈ t, w j ≤ C * R i)
    (s : Finset J) (a b : ℝ) (hab : a ≤ b)
    (hfit : ∀ i ∈ s, a ≤ x i - R i / 4 ∧ x i + R i / 4 ≤ b) :
    ∑ j ∈ s, w j ≤ 2 * C * (b - a) := by
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s R hs
    let p := fun j => x j < x i - R i / 2
    let q := fun j => x i + R i / 2 < x j
    let left := s.filter p
    let rest := s.filter fun j => ¬p j
    let right := rest.filter q
    let mid := rest.filter fun j => ¬q j
    have hL : left ⊂ s := by
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have hj : x i < x i - R i / 2 := (Finset.mem_filter.mp (h hi)).2
      linarith [hr i]
    have hR : right ⊂ s := by
      refine ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _), fun h => ?_⟩
      have hj : x i + R i / 2 < x i := (Finset.mem_filter.mp (h hi)).2
      linarith [hr i]
    have h₁ := ih left hL a (x i - R i / 4) (hfit i hi).1 (by
      intro j hj
      obtain ⟨hjs, hlt⟩ := Finset.mem_filter.mp hj
      change x j < x i - R i / 2 at hlt
      exact ⟨(hfit j hjs).1, by linarith [hmax j hjs]⟩)
    have h₂ := ih right hR (x i + R i / 4) b (hfit i hi).2 (by
      intro j hj
      obtain ⟨hjr, hgt⟩ := Finset.mem_filter.mp hj
      have hjs : j ∈ s := (Finset.mem_filter.mp hjr).1
      change x i + R i / 2 < x j at hgt
      exact ⟨by linarith [hmax j hjs], (hfit j hjs).2⟩)
    have h₃ := hloc i mid (by
      intro j hj
      obtain ⟨hjr, hnq⟩ := Finset.mem_filter.mp hj
      have hnp : ¬ x j < x i - R i / 2 := (Finset.mem_filter.mp hjr).2
      change ¬ x i + R i / 2 < x j at hnq
      rw [abs_le]
      constructor <;> linarith)
    have eq₁ : ∑ j ∈ left, w j + ∑ j ∈ rest, w j = ∑ j ∈ s, w j :=
      Finset.sum_filter_add_sum_filter_not s p w
    have eq₂ : ∑ j ∈ right, w j + ∑ j ∈ mid, w j = ∑ j ∈ rest, w j :=
      Finset.sum_filter_add_sum_filter_not rest q w
    linarith only [h₁, h₂, h₃, eq₁, eq₂]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hab)

#print axioms birth_finite_cover
end KpzJumpAudit.FiniteLPP
