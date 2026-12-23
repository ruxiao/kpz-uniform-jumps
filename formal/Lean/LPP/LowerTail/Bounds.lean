module

public import LPP.LowerTail.Passage
public import LPP.LowerTail.Resample
public import LPP.Shape.Cost
import LPP.Paths.Influence
import Mathlib.Tactic.Linarith

/-!
# Lemma 3.2, equations (3.5) and (3.6), pp. 37–38

The fixed endpoint bounds are proved for every reachable terminal.
The free endpoint statements use an integrable real version of the
supremum on p. 36. The lower bound on its negative mass also uses (3.4).
All constants are uniform in the height, terminal and centering.
-/

@[expose] public section

open MeasureTheory

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {p q : ℝ} {m j : ℤ} {hm : 0 < m} {U : (Site → ℝ) → ℝ}

/-- Proved. The arrival sum omits precisely the starting weight, including
for a path of length zero. -/
theorem endpoint_resample (p q : ℝ) (hm : 0 < m) (hj : 0 ≤ j)
    (z : (Site → ℝ) × ℝ) :
    endpointValue (resample 0 z) p q hm hj =
      endpointValue z.1 p q hm hj + (z.2 - z.1 0) := by
  have h : (0 : Site) ≤ (j, m - 1) := ⟨hj, by change 0 ≤ m - 1; omega⟩
  have he : arrival (resample 0 z) h = arrival z.1 h := by
    have hoff (v : Site) (hv : 0 < v) : resample 0 z v = z.1 v :=
      Function.update_of_ne hv.ne' _ _
    exact le_antisymm (arrival_mono_on h fun v hv _ => (hoff v hv).le)
      (arrival_mono_on h fun v hv _ => (hoff v hv).ge)
  rw [arrival_eq_passage, arrival_eq_passage, show resample 0 z 0 = z.2 from
    Function.update_self _ _ _] at he
  unfold endpointValue rowValue
  linarith only [he]

theorem endpoint_initialWeight (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) (hm : 0 < m) (hj : 0 ≤ j) :
    HasInitialWeight μ (fun ω => endpointValue ω p q hm hj) :=
  .of_forall (endpoint_resample p q hm hj)

/-- Proved. Both assertions of (3.5) for a fixed endpoint. -/
theorem endpoint_bounds (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (hj : 0 ≤ j) :
    let M := absMean (iid μ) (fun ω => endpointValue ω p q hm hj)
    weightSpread μ ≤ M ∧ ∀ z : ℝ,
      (iid μ).real {ω | endpointValue ω p q hm hj ≤ -z * M} ≤
        Real.exp (1 / 4) * Real.exp (-z / 16) := by
  have hi := Shape.integrable_endpoint hμ p q hm hj
  have hl := (endpoint_initialWeight μ p q hm hj).absMean_lower hμ hi
  exact ⟨hl, (endpointValue_cdf_logConcave hμ p q hm hj).left_tail
    hi rfl ((weightSpread_pos hμ).trans_le hl)⟩

/-- Proved. The finite sublevels determine the real value of the supremum. -/
theorem free_le_iff {ω : Site → ℝ} {u : ℝ}
    (hu : freeValue ω p q hm = ↑u) (a : ℝ) :
    u ≤ a ↔ ∀ n : ℕ, endpointValue ω p q hm (Int.natCast_nonneg n) ≤ a := by
  rw [← WithTop.coe_le_coe, ← hu]
  simp only [freeValue, ciSup_le_iff (OrderTop.bddAbove _), WithTop.coe_le_coe]

/-- Proved. The shift of every terminal score is common, so it also shifts
the free score on the event where the two versions are finite. -/
theorem free_initialWeight (hU : ∀ᵐ ω ∂iid μ, freeValue ω p q hm = ↑(U ω)) :
    HasInitialWeight μ U := by
  have h₁ := (resample_preserving μ 0).quasiMeasurePreserving.ae hU
  have h₂ := (measurePreserving_fst (ν := μ)).quasiMeasurePreserving.ae hU
  filter_upwards [h₁, h₂] with z hz hz'
  apply eq_of_forall_ge_iff
  intro a
  rw [free_le_iff hz, ← le_sub_iff_add_le, free_le_iff hz']
  simp only [endpoint_resample, le_sub_iff_add_le]

theorem endpoint_le_free_ae (hU : ∀ᵐ ω ∂iid μ, freeValue ω p q hm = ↑(U ω)) (hj : 0 ≤ j) :
    (fun ω => endpointValue ω p q hm hj) ≤ᵐ[iid μ] U := by
  filter_upwards [hU] with ω hω
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
  exact (free_le_iff hω _).mp le_rfl n

theorem free_cdf_of_ae_eq (hμ : ConditionB μ)
    (hU : ∀ᵐ ω ∂iid μ, freeValue ω p q hm = ↑(U ω)) : CDFLogConcave (iid μ) U := by
  have he (a : ℝ) : (iid μ).real {ω | U ω ≤ a} =
      (iid μ).real {ω | freeValue ω p q hm ≤ ↑a} := by
    apply measureReal_congr
    filter_upwards [hU] with ω hω
    simp [hω]
  intro a b t ht ht'
  rw [he, he, he]
  exact freeValue_cdf_logConcave (Or.inl hμ) p q hm a b t ht ht'

/-- Conditional on the integrable finite version of the free score.
The first two bounds in (3.5) hold with the fixed endpoint constants. -/
theorem free_bounds (hμ : ConditionB μ)
    (hU : ∀ᵐ ω ∂iid μ, freeValue ω p q hm = ↑(U ω)) (hi : Integrable U (iid μ)) :
    weightSpread μ ≤ absMean (iid μ) U ∧ ∀ z : ℝ,
      (iid μ).real {ω | U ω ≤ -z * absMean (iid μ) U} ≤
        Real.exp (1 / 4) * Real.exp (-z / 16) := by
  have hl := (free_initialWeight hU).absMean_lower hμ hi
  exact ⟨hl, (free_cdf_of_ae_eq hμ hU).left_tail hi rfl ((weightSpread_pos hμ).trans_le hl)⟩

/-- Conditional on integrability, finiteness and the second inequality of
(3.4). The last estimate of (3.5) has probability at least `1/34`. -/
theorem free_mass_left (hμ : ConditionB μ)
    (hU : ∀ᵐ ω ∂iid μ, freeValue ω p q hm = ↑(U ω)) (hi : Integrable U (iid μ))
    (hmean : (∫ ω, U ω ∂iid μ) ≤ 0) :
    1 / 34 ≤ (iid μ).real {ω | U ω ≤ -(absMean (iid μ) U / 4)} :=
  (free_cdf_of_ae_eq hμ hU).mass_left hi rfl
    ((weightSpread_pos hμ).trans_le (free_bounds hμ hU hi).1) hmean

/-- Conditional on the integrable finite version of the free score.
The cost estimate (3.6) holds with the numerical constant `4`. -/
theorem cost_le_of_endpoint_mass (hμ : ConditionB μ)
    (hU : ∀ᵐ ω ∂iid μ, freeValue ω p q hm = ↑(U ω)) (hi : Integrable U (iid μ))
    (hj : 0 ≤ j) {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η)
    (hmass : η ≤ (iid μ).real {ω | -h ≤ endpointValue ω p q hm hj}) :
    Shape.cost μ p q hm hj ≤ 4 * (h / η + absMean (iid μ) U / η ^ 2) := by
  have hx := Shape.integrable_endpoint hμ p q hm hj
  apply (endpointValue_cdf_logConcave hμ p q hm hj).neg_mean_le
    hx hi (endpoint_le_free_ae hU hj) le_rfl
    ((weightSpread_pos hμ).trans_le (free_bounds hμ hU hi).1) hh hη
  refine hmass.trans_eq (measureReal_congr ?_)
  filter_upwards [(endpoint_initialWeight μ p q hm hj).ae_ne hμ hx (-h)] with ω hω
  exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hω), le_of_lt⟩

end LPP.LowerTail
