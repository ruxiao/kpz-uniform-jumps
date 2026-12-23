module

public import LPP.Stationary.OriginsProfile
import Mathlib.Tactic.Linarith

/-!
# Uniform localization of the set of maximizing origins, pp. 32–33

Proved almost surely for every bounded perturbation of each earlier
profile. We use a second price strictly between the mean and the given
price. Its finite output bounds every competitor for the original price
by a function decreasing linearly with the column.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {ω : Environment} {s : ℕ} {i : ℤ} {p p' q q' : ℝ}

private theorem exists_output_of_cutoff (hs : 0 < s) {h : ℤ → ℝ}
    {R : ℤ} (hR : i ≤ R)
    (hcut : ∀ k : ℤ, R < k → ∀ hik : i ≤ k, originValue ω hs hik + h k <
      originValue ω hs (le_refl i) + h i) :
    ∃ v, IsOutput ω h s i v ∧
      ∀ k : ℤ, R < k → ∀ hik : i ≤ k, originValue ω hs hik + h k < v := by
  let f (k : ℤ) := if hik : i ≤ k then originValue ω hs hik + h k else 0
  have hi : i ∈ Finset.Icc i R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
  obtain ⟨l, hl, hm⟩ := Finset.exists_max_image _ f ⟨i, hi⟩
  have hl' := (Finset.mem_Icc.mp hl).1
  have hv : originValue ω hs (le_refl i) + h i ≤ f l := by
    simpa only [f, dite_eq_left le_rfl] using hm i hi
  have hout : IsOutput ω h s i (f l) := by
    refine (isOutput_pos hs).mpr ⟨fun k hk ↦ ?_, l, hl', ?_⟩
    · rcases le_or_gt k R with hkr | hrk
      · simpa only [f, dite_eq_left hk] using hm k (Finset.mem_Icc.mpr ⟨hk, hkr⟩)
      · exact (hcut k hrk hk).le.trans hv
    · exact dite_eq_left hl'
  exact ⟨f l, hout, fun k hkr hk ↦ (hcut k hkr hk).trans_le hv⟩

/-- The cutoff is uniform over an entire family of boundary profiles.
Only a lower bound at the initial column and an upper bound at the other
columns are needed. -/
theorem IsOutput.cutoff {g : ℤ → ℝ} {u : ℝ} (ho : IsOutput ω g s i u)
    {δ : ℝ} (hδ : 0 < δ) (A C : ℝ) :
    ∃ R : ℤ, i ≤ R ∧ ∀ h : ℤ → ℝ, A ≤ h i →
      (∀ k ≥ i, h k ≤ g k + C - δ * k) →
      ∃ v, IsOutput ω h s i v ∧
        ∀ hs : 0 < s, ∀ k : ℤ, R < k → ∀ hik : i ≤ k, originValue ω hs hik + h k < v := by
  rcases s.eq_zero_or_pos with rfl | hs
  · exact ⟨i, le_rfl, fun h _ _ ↦ ⟨h i, by simp, fun hs ↦ (lt_irrefl _ hs).elim⟩⟩
  let B := originValue ω hs (le_refl i) + A
  obtain ⟨r, hr⟩ := exists_int_gt ((u + C - B) / δ)
  refine ⟨max i r, le_max_left _ _, ?_⟩
  intro h ha hc
  have hcut (k : ℤ) (hk : max i r < k) (hik : i ≤ k) :
      originValue ω hs hik + h k < originValue ω hs (le_refl i) + h i := by
    have hrk : (r : ℝ) < k := by exact_mod_cast (le_max_right _ _).trans_lt hk
    have ht := (div_lt_iff₀ hδ).mp (hr.trans hrk)
    unfold B at ht
    linarith only [ht, ha, hc k hik, ho.le hs hik]
  obtain ⟨v, hv, hl⟩ := exists_output_of_cutoff hs (le_max_left i r) hcut
  exact ⟨v, hv, fun _ ↦ hl⟩

/-- A lower price gives an upper bound on the original profile with a
linear gain at the starting column. -/
theorem Optimal.price_comparison (ho : Optimal p q ω) (ho' : Optimal p' q' ω)
    (hp : p' ≤ p) (x : Site) :
    profile p q ω x ≤ profile p' q' ω x - (p - p') * x.1 := by
  by_cases hx : x.2 < 0
  · obtain ⟨y, hy, h, he⟩ := (ho x hx).2
    have hb := (ho' x hx).1 _ hy h
    have hc : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast h.1
    unfold payoff at he hb
    linarith only [he, hb, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hp)]
  · rw [profile_boundary _ _ _ (not_lt.mp hx), profile_boundary _ _ _ (not_lt.mp hx)]
    exact le_of_eq (by ring)

/-- All earlier profiles are included, with the deterministic affine
boundary as the case `r = 0`. The input perturbation may depend on the
entire environment and need not be monotone. -/
theorem Optimal.perturbed_output (ho : Optimal p q ω) (ho' : Optimal p' q' ω)
    (hp : p' < p) {r : ℤ} (hr : r ≤ 0) (s : ℕ) (i : ℤ) (C : ℝ) :
    ∃ R : ℤ, i ≤ R ∧ ∀ h : ℤ → ℝ,
      (∀ k ≥ i, |h k - profile p q ω (k, r)| ≤ C) →
      ∃ v, IsOutput (translate (0, r) ω) h s i v ∧
        ∀ hs : 0 < s, ∀ k : ℤ, R < k → ∀ hik : i ≤ k,
          originValue (translate (0, r) ω) hs hik + h k < v := by
  obtain ⟨R, hR, hcut⟩ := (ho'.output hr s i).cutoff (sub_pos.mpr hp)
    (profile p q ω (i, r) - C) C
  refine ⟨R, hR, fun h hh ↦ hcut h ?_ ?_⟩
  · linarith only [(abs_le.mp (hh i le_rfl)).1]
  · intro k hk
    have he := ho.price_comparison ho' hp.le (k, r)
    dsimp only at he
    linarith only [he, (abs_le.mp (hh k hk)).2]

/-- Proved simultaneously for all bounded perturbations, base rows, lengths
and initial columns. The bound on maximizing columns may be random. -/
theorem ae_perturbed_output {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, ∀ r : ℤ, r ≤ 0 → ∀ (s : ℕ) (i : ℤ) (C : ℝ),
      ∃ R : ℤ, i ≤ R ∧ ∀ h : ℤ → ℝ,
        (∀ k ≥ i, |h k - profile p (Shape.price μ p) ω (k, r)| ≤ C) →
        ∃ v, IsOutput (translate (0, r) ω) h s i v ∧
          ∀ hs : 0 < s, ∀ k : ℤ, R < k → ∀ hik : i ≤ k,
            originValue (translate (0, r) ω) hs hik + h k < v := by
  obtain ⟨p', hp', hpp⟩ := exists_between hp
  filter_upwards [ae_optimal hμ hp, ae_optimal hμ hp'] with ω ho ho'
  exact fun _ hr ↦ ho.perturbed_output ho' hpp hr

theorem ae_bounded_affine_output {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, ∀ (s : ℕ) (i : ℤ) (C : ℝ) (h : ℤ → ℝ),
      (∀ k ≥ i, |h k - -p * k| ≤ C) → ∃ v, IsOutput ω h s i v := by
  filter_upwards [ae_perturbed_output hμ hp] with ω ho
  intro s i C h hh
  obtain ⟨_, _, hcut⟩ := ho 0 le_rfl s i C
  obtain ⟨v, hv, _⟩ := hcut h fun k hk ↦ by
    rw [profile_boundary _ _ _ (by simp)]
    exact hh k hk
  have ht : translate (0, 0) ω = ω := funext fun z ↦ congrArg ω (add_zero z)
  exact ⟨v, ht ▸ hv⟩

end LPP.Stationary

