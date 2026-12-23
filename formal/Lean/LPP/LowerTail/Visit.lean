module

public import LPP.LowerTail.VisitEvent
import Mathlib.Tactic.Linarith

/-!
# Integration at a single marked site of the free piece, p. 40

Resample the site and test a maximizing path for the old weight against
the maximum for the new weight. A visiting path changes by the difference
of the weights. An avoiding path has the same score. This permits applying
the scalar integration identity conditionally on the other weights.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ} {ω : Site → ℝ}
  {z y : Site}

theorem rowScore_resample_pair {w : Site} (c : Path w y) (p q : ℝ) (z : Site)
    (ω : Site → ℝ) (x t : ℝ) :
    c.rowScore (resample z (ω, t)) p q = c.rowScore (resample z (ω, x)) p q +
      if z ∈ insert y c.departureSites then t - x else 0 := by
  have hsites : c.extendNorth.departureSites = insert y c.departureSites := by
    simp [Path.extendNorth, Path.departureSites_append, Path.departureSites]
  have hdiff (v : Site) : resample z (ω, t) v - resample z (ω, x) v =
      if v = z then t - x else 0 := by
    by_cases h : v = z <;> simp [resample, h]
  rw [Path.rowScore_eq_centeredDeparture, Path.rowScore_eq_centeredDeparture]
  unfold Path.centeredDeparture
  rw [← sub_eq_iff_eq_add']
  simp only [sub_sub_sub_cancel_right, Path.departure_eq_sum_sites, ← Finset.sum_sub_distrib,
    hdiff, Finset.sum_ite_eq', hsites]

private def Attained (p q : ℝ) (hm : 0 < m) (ω : Site → ℝ) : Prop :=
  (∀ (y : Site) (c : Path 0 y), y.2 = m - 1 → c.rowScore ω p q ≤ freeScore p q hm ω) ∧
  ∃ (y : Site) (c : Path 0 y), y.2 = m - 1 ∧ c.rowScore ω p q = freeScore p q hm ω

private theorem ae_attained (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, Attained p (Shape.price μ p) hm ω := by
  filter_upwards [ae_unique_free_piece hμ hp] with ω hω
  obtain ⟨h₁, ⟨y, c⟩, h₂, _⟩ := hω 0 m hm
  have he : translate 0 ω = ω := funext fun v ↦ congrArg ω (add_zero v)
  simp only [he, Prod.snd_zero, zero_add] at h₁ h₂
  exact ⟨h₁, y, c, h₂⟩

private theorem integral_resampled_visit (hμ : ConditionB μ) (hm : 0 < m)
    (E : Finset ℤ) (z : Site) (a b : ℝ)
    (hg : ∀ᵐ x ∂μ, Attained p q hm (resample z (ω, x)) ∧
      freeScore p q hm (resample z (ω, x)) ≠ a ∧ freeScore p q hm (resample z (ω, x)) ≠ b) :
    (∫ x, steinClip a b (freeScore p q hm (resample z (ω, x))) *
      marked μ p q m E z (resample z (ω, x)) ∂μ) =
    ∫ x, visitReward hμ p q hm E z a b (resample z (ω, x)) ∂μ := by
  let R := fun x ↦ resample z (ω, x)
  let U := fun x ↦ freeScore p q hm (R x)
  let V := R ⁻¹' visit p q hm z
  let G := {x | Attained p q hm (R x) ∧ U x ≠ a ∧ U x ≠ b}
  have hv (x : ℝ) (_hx : x ∈ G) (hxv : x ∈ V) (t : ℝ) (ht : t ∈ G) :
      U x + (t - x) ≤ U t := by
    obtain ⟨y, c, hy, hc, hz⟩ := hxv
    have h := ht.1.1 y c hy
    unfold R at h
    rw [rowScore_resample_pair c p q z ω x t, ite_eq_left hz, hc] at h
    exact h
  have ha (x : ℝ) (hx : x ∈ G) (hxv : x ∉ V) (t : ℝ) (ht : t ∈ G) :
      U x ≤ U t := by
    obtain ⟨y, c, hy, hc⟩ := hx.1.2
    have hz : z ∉ insert y c.departureSites := fun h ↦ hxv ⟨y, c, hy, hc, h⟩
    have h := ht.1.1 y c hy
    unfold R at h
    rw [rowScore_resample_pair c p q z ω x t, ite_eq_right hz, add_zero, hc] at h
    exact h
  have hi := hμ.integral_steinClip_visit a b (show ∀ᵐ x ∂μ, x ∈ G from hg) hv ha
  have hz (x : ℝ) : resample z (ω, x) z = x := Function.update_self ..
  calc
    _ = ∫ x, mark p q m E z ω * (steinClip a b (U x) * (2 * cdf μ x - 1)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [marked, mark_resample _ _ _ _ le_rfl, hz, mul_left_comm]
    _ = _ := by
      rw [integral_const_mul, hi, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      have he : U x ∈ Icc a b ↔ U x ∈ Ioo a b :=
        ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 hx.2.1.symm, lt_of_le_of_ne h.2 hx.2.2⟩,
          fun h ↦ ⟨h.1.le, h.2.le⟩⟩
      have hmem : x ∈ V ∩ U ⁻¹' Icc a b ↔
          resample z (ω, x) ∈ visit p q hm z ∩ freeScore p q hm ⁻¹' Ioo a b :=
        and_congr_right fun _ ↦ he
      dsimp only [visitReward]
      by_cases ht : x ∈ V ∩ U ⁻¹' Icc a b
      · rw [indicator_of_mem ht, indicator_of_mem (hmem.mp ht), mark_resample _ _ _ _ le_rfl, hz]
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mpr ht), mul_zero]

/-- A single term of the identity on p. 40, for every site and every pair
of real clipping levels. The mark is unchanged by resampling that site. -/
theorem integral_steinClip_marked (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hm : 0 < m)
    (E : Finset ℤ) (z : Site) (a b : ℝ) :
    (∫ ω, steinClip a b (freeScore p (Shape.price μ p) hm ω) *
      marked μ p (Shape.price μ p) m E z ω ∂iid μ) =
      ∫ ω, visitReward hμ p (Shape.price μ p) hm E z a b ω ∂iid μ := by
  rw [integral_resample μ z (integrable_steinClip_marked hμ _ _ hm E z a b),
    integral_resample μ z (integrable_visitReward hμ _ _ hm E z a b)]
  have hi := (freeScore_spec hμ hp hm).2.1
  have hw := free_initialWeight (freeScore_spec hμ hp hm).1
  have he := (ae_attained hμ hp hm).and ((hw.ae_ne hμ hi a).and (hw.ae_ne hμ hi b))
  have hr := (resample_preserving μ z).quasiMeasurePreserving.ae he
  apply integral_congr_ae
  exact (Measure.ae_ae_of_ae_prod hr).mono fun _ h ↦ integral_resampled_visit hμ hm E z a b h

end LPP.LowerTail

