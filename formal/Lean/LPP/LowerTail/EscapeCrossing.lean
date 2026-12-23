module

public import LPP.LowerTail.ScalesRegular
public import LPP.Paths.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Moving a high score to a prescribed displacement

Proved, p. 39. For any set of target columns on one side of a threshold,
the high-score event is increasing. Harris's inequality compares it with
another increasing event, a translated score at a cost minimizer. Crossing
the two paths gives a bound on the cost of the threshold displacement.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {p V z η : ℝ} {i y j : ℕ}

/-- Some path from the origin ending in `S` scores at least `a`. -/
def reachesScore (p q : ℝ) (hm : 0 < m) (S : Set ℕ) (a : ℝ) : Set (Site → ℝ) :=
  {ω | ∃ j ∈ S, a ≤ endpointValue ω p q hm (Int.natCast_nonneg j)}

private theorem measurable_endpoint_nat (p q : ℝ) (hm : 0 < m) (j : ℕ) :
    Measurable (fun ω ↦ endpointValue ω p q hm (Int.natCast_nonneg j)) :=
  measurable_rowValue_of_rows (W := id) p q _ (fun v _ _ ↦ measurable_pi_apply v)

private theorem monotone_endpoint_nat (p q : ℝ) (hm : 0 < m) (j : ℕ) :
    Monotone (fun ω ↦ endpointValue ω p q hm (Int.natCast_nonneg j)) := by
  intro ω ω' h
  exact sub_le_sub (sub_le_sub (add_le_add (monotone_passage _ h) (h _)) le_rfl) le_rfl

theorem measurableSet_reachesScore (p q : ℝ) (hm : 0 < m) (S : Set ℕ) (a : ℝ) :
    MeasurableSet (reachesScore p q hm S a) := by
  have he : reachesScore p q hm S a =
      ⋃ j : S, {ω | a ≤ endpointValue ω p q hm (Int.natCast_nonneg j.val)} := by
    ext ω
    constructor
    · rintro ⟨j,hj,h⟩
      exact mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact ⟨j, j.property, hj⟩
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ measurableSet_le measurable_const
    (measurable_endpoint_nat p q hm j)

theorem isUpperSet_reachesScore (p q : ℝ) (hm : 0 < m) (S : Set ℕ) (a : ℝ) :
    IsUpperSet (reachesScore p q hm S a) := by
  rintro ω ω' h ⟨j, hj, he⟩
  exact ⟨j, hj, he.trans (monotone_endpoint_nat p q hm j h)⟩

private theorem translated_endpoint (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m)
    {x : ℤ} (h : x ≤ j) :
    endpointValue ω p q hm h =
      endpointValue (translate (x, 0) ω) p q hm (Int.natCast_nonneg ((j : ℤ) - x).toNat) := by
  simp [endpointValue, rowValue, Int.toNat_of_nonneg (sub_nonneg.mpr h),
    passage_translate, translate, Prod.mk_add_mk]

/-- Swap the tails at a crossing. The other score is bounded by the free
maximum from column `y - i`. The order of the three columns may be reversed. -/
theorem crossing_free_bound (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m)
    (h : (i ≤ y ∧ y ≤ j) ∨ (j ≤ y ∧ y ≤ i))
    (hu : freeValue (translate ((y : ℤ) - i, 0) ω) p q hm =
      ↑(freeScore p q hm (translate ((y : ℤ) - i, 0) ω))) :
    endpointValue ω p q hm (Int.natCast_nonneg j) +
        endpointValue (translate ((y : ℤ) - i, 0) ω) p q hm (Int.natCast_nonneg i) ≤
      endpointValue ω p q hm (Int.natCast_nonneg y) +
        freeScore p q hm (translate ((y : ℤ) - i, 0) ω) := by
  let x := (y : ℤ) - i
  have hxy : x ≤ y := by unfold x; omega
  have hxj : x ≤ j := by unfold x; omega
  have he : endpointValue ω p q hm hxy =
      endpointValue (translate ((y : ℤ) - i, 0) ω) p q hm (Int.natCast_nonneg i) := by
    rw [translated_endpoint ω p q hm hxy]
    simp [x]
  have hb : endpointValue ω p q hm hxj ≤ freeScore p q hm (translate ((y : ℤ) - i, 0) ω) := by
    rw [translated_endpoint ω p q hm hxj]
    exact (free_le_iff hu _).mp le_rfl _
  rw [← he]
  refine le_trans ?_ (add_le_add le_rfl hb)
  rcases h with h | h
  · exact endpointValue_four_point ω p q hm (show 0 ≤ x by unfold x; omega) hxy
      (show (y : ℤ) ≤ j by omega)
  · rw [add_comm, add_comm (endpointValue ω p q hm (Int.natCast_nonneg y))]
    exact endpointValue_four_point ω p q hm (show x ≤ 0 by unfold x; omega)
      (Int.natCast_nonneg j) (show (j : ℤ) ≤ y by omega)

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
include hμ hp

/-- A prescribed translated minimizer has score at least `-2V` with
probability at least one half. -/
private theorem minimizer_good {hm : 0 < m} (hV : costScale μ p hm ≤ V) (x : Site) :
    1 / 2 ≤ (iid μ).real {ω | -(2 * V) ≤ endpointValue (translate x ω) p (price μ p) hm
      (Int.natCast_nonneg (firstMin μ p hm))} := by
  let i := firstMin μ p hm
  let X (ω : Site → ℝ) := endpointValue ω p (price μ p) hm (Int.natCast_nonneg i)
  let A := {ω | -(2 * V) ≤ X ω}
  have ha : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_endpoint_nat p (price μ p) hm i)
  have hv := (costScale_pos hμ hp hm).trans_le hV
  have hi : Integrable (fun ω ↦ (X ω)⁻) (iid μ) :=
    (integrable_endpoint hμ p (price μ p) hm (Int.natCast_nonneg i)).neg.sup (integrable_const _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ negPart_nonneg _) hi (2 * V)
  have hb := endpoint_loss_le hμ hp hm (firstMin μ p hm)
  rw [firstMin_spec hμ hp] at hb
  have hbad : (iid μ).real Aᶜ ≤ 1 / 2 := by
    refine (measureReal_mono (μ := iid μ) (s₂ := {ω | 2 * V ≤ (X ω)⁻}) ?_).trans ?_
    · intro ω h
      have ht : X ω < -(2 * V) := lt_of_not_ge h
      exact (show 2 * V ≤ -X ω by linarith).trans le_sup_left
    · apply le_of_mul_le_mul_left _ (show 0 < 2 * V by positivity)
      exact hmarkov.trans (hb.trans (hV.trans_eq (by ring)))
  change 1 / 2 ≤ (iid μ).real (translate x ⁻¹' A)
  rw [(iid_translate μ x).measureReal_preimage ha.nullMeasurableSet]
  rw [probReal_compl_eq_one_sub ha] at hbad
  linarith only [hbad]

private theorem translated_free_tail {hm : 0 < m} (hV : costScale μ p hm ≤ V)
    (x : Site) (hη : 0 < η) :
    (iid μ).real {ω | 4 * V / η ≤ freeScore p (price μ p) hm (translate x ω)} ≤ η / 4 := by
  let U := freeScore p (price μ p) hm
  have ha : MeasurableSet {ω | 4 * V / η ≤ U ω} :=
    measurableSet_le measurable_const (measurable_freeScore _ _ _)
  change (iid μ).real (translate x ⁻¹' {ω | 4 * V / η ≤ U ω}) ≤ η / 4
  rw [(iid_translate μ x).measureReal_preimage ha.nullMeasurableSet]
  have hi := (freeScore_spec hμ hp hm).2.1
  have hv := (costScale_pos hμ hp hm).trans_le hV
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ abs_nonneg _) hi.abs (4 * V / η)
  refine (measureReal_mono (μ := iid μ) (s₂ := {ω | 4 * V / η ≤ |U ω|})
    (fun ω h ↦ (show 4 * V / η ≤ U ω from h).trans (le_abs_self _))).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 4 * V / η by positivity)
  refine hmarkov.trans ((freeAbsMean_le_scale hμ hp hm).trans (hV.trans_eq ?_))
  field_simp

/-- If high scores occur with probability `η` beyond a threshold `y`,
then a fixed endpoint at `y` scores at least the stated amount with
probability at least `η/4`. -/
theorem reach_to_endpoint {hm : 0 < m} (hV : costScale μ p hm ≤ V) (S : Set ℕ)
    (hS : ∀ j ∈ S, (firstMin μ p hm ≤ y ∧ y ≤ j) ∨ (j ≤ y ∧ y ≤ firstMin μ p hm))
    (hη : 0 < η)
    (hprob : η ≤ (iid μ).real (reachesScore p (price μ p) hm S (-(z * V)))) :
    η / 4 ≤ (iid μ).real {ω | -((z + 2) * V + 4 * V / η) ≤
      endpointValue ω p (price μ p) hm (Int.natCast_nonneg y)} := by
  let i := firstMin μ p hm
  let x : Site := ((y : ℤ) - i, 0)
  let q := price μ p
  let A := reachesScore p q hm S (-(z * V))
  let B := {ω | -(2 * V) ≤ endpointValue (translate x ω) p q hm (Int.natCast_nonneg i)}
  let D := {ω | 4 * V / η ≤ freeScore p q hm (translate x ω)}
  let E := {ω | -((z + 2) * V + 4 * V / η) ≤ endpointValue ω p q hm (Int.natCast_nonneg y)}
  have hB : IsUpperSet B := by
    intro ω ω' h hω
    have h' : translate x ω ≤ translate x ω' := fun v ↦ h (v + x)
    exact (show -(2 * V) ≤ endpointValue (translate x ω) p q hm _ from hω).trans
      (monotone_endpoint_nat p q hm i h')
  have hmB : MeasurableSet B :=
    measurableSet_le measurable_const ((measurable_endpoint_nat p q hm i).comp
      (iid_translate μ x).measurable)
  have hAB : (iid μ).real A * (iid μ).real B ≤ (iid μ).real (A ∩ B) :=
    AhlbergHoffman.Strict.Percolation.infinitePi_harris (X := fun _ : Site ↦ ℝ) (fun _ ↦ μ)
      (isUpperSet_reachesScore _ _ _ _ _) hB (measurableSet_reachesScore _ _ _ _ _) hmB
  have hlow : η * (1 / 2) ≤ (iid μ).real (A ∩ B) :=
    (mul_le_mul hprob (minimizer_good hμ hp hV x) (by norm_num) measureReal_nonneg).trans hAB
  have hinc : (iid μ).real (A ∩ B) ≤ (iid μ).real (E ∪ D) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [(iid_translate μ x).quasiMeasurePreserving.ae
      (freeScore_spec hμ hp hm).1] with ω hω
    rintro ⟨⟨j, hj, he⟩, hb⟩
    by_cases hd : ω ∈ D
    · exact Or.inr hd
    left
    have h₁ := crossing_free_bound ω p q hm (hS j hj) hω
    have h₂ : freeScore p q hm (translate x ω) < 4 * V / η := lt_of_not_ge hd
    change endpointValue ω p q hm (Int.natCast_nonneg j) +
      endpointValue (translate x ω) p q hm (Int.natCast_nonneg i) ≤
      endpointValue ω p q hm (Int.natCast_nonneg y) + freeScore p q hm (translate x ω) at h₁
    change -(2 * V) ≤ endpointValue (translate x ω) p q hm (Int.natCast_nonneg i) at hb
    change -((z + 2) * V + 4 * V / η) ≤ endpointValue ω p q hm (Int.natCast_nonneg y)
    linarith only [he, hb, h₁, h₂]
  have hD : (iid μ).real D ≤ η / 4 := translated_free_tail hμ hp hV x hη
  have h := hlow.trans (hinc.trans (measureReal_union_le E D))
  change η / 4 ≤ (iid μ).real E
  linarith only [h, hD]

/-- Quantitative comparison for any target set with an intervening
threshold column, using (3.6). -/
theorem reach_to_cost {hm : 0 < m} (hV : costScale μ p hm ≤ V) (hz : 1 ≤ z)
    (S : Set ℕ)
    (hS : ∀ j ∈ S, (firstMin μ p hm ≤ y ∧ y ≤ j) ∨ (j ≤ y ∧ y ≤ firstMin μ p hm))
    (hη : 0 < η)
    (hprob : η ≤ (iid μ).real (reachesScore p (price μ p) hm S (-(z * V)))) :
    η ^ 2 * endpointCost μ p hm y ≤ (48 * z * η + 128) * V := by
  have hv := (costScale_pos hμ hp hm).trans_le hV
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have ht := reach_to_endpoint hμ hp hV S hS hη hprob
  have hc := endpoint_cost_bound hμ hp hm (Int.natCast_nonneg y)
    (h := (z + 2) * V + 4 * V / η) (η := η / 4) (by positivity) (by positivity) ht
  change endpointCost μ p hm y ≤ _ at hc
  field_simp at hc
  have hd := (freeAbsMean_le_scale hμ hp hm).trans hV
  linarith only [hc, hd, mul_le_mul_of_nonneg_right hz (mul_pos hη hv).le]

end LPP.LowerTail
