module

public import LPP.LowerTail.FreeLimit
public import LPP.LowerTail.Mean
import Mathlib.Tactic.Linarith

/-! # The maximum over all terminals and the conclusions of Lemma 3.2 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {m j : ℤ}

theorem freeScore_spec (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hm : 0 < m) :
    (∀ᵐ ω ∂iid μ, freeValue ω p (price μ p) hm = ↑(freeScore p (price μ p) hm ω)) ∧
    Integrable (freeScore p (price μ p) hm) (iid μ) ∧
    (∫ ω, freeScore p (price μ p) hm ω ∂iid μ) ≤ 0 ∧
    Tendsto (windowMean μ p (price μ p) hm) atTop
      (𝓝 (∫ ω, freeScore p (price μ p) hm ω ∂iid μ)) :=
  freeScore_of_windows hμ (windowMean_nonpos hμ _ _ (fun hu => price_lattice hμ hp hu) hm)

theorem endpoint_decay (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, Tendsto
      (fun n : ℕ => endpointValue ω p (price μ p) hm (Int.natCast_nonneg n)) atTop atBot := by
  obtain ⟨r, hr, hrp⟩ := exists_between hp
  filter_upwards [(freeScore_spec hμ hr hm).1] with ω hω
  have hu := (free_le_iff hω _).mp le_rfl
  apply tendsto_atBot.2
  intro a
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((freeScore r (price μ r) hm ω + (price μ r - price μ p)*m - a) / (p-r)))
  filter_upwards [ht] with n hn
  rw [div_le_iff₀ (sub_pos.mpr hrp)] at hn
  have hc := hu n
  simp only [endpointValue, rowValue, Int.cast_natCast, Int.cast_zero, Int.cast_sub, Int.cast_one] at hc ⊢
  linarith only [hc,hn]

theorem freeScore_attained (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∃ i : ℕ, freeScore p (price μ p) hm ω =
      endpointValue ω p (price μ p) hm (Int.natCast_nonneg i) := by
  filter_upwards [(freeScore_spec hμ hp hm).1, endpoint_decay hμ hp hm] with ω hω ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_le_atBot
    (endpointValue ω p (price μ p) hm (Int.natCast_nonneg 0))))
  obtain ⟨i, -, hi⟩ := window_attained ω p (price μ p) hm N
  refine ⟨i, le_antisymm ?_ ((free_le_iff hω _).mp le_rfl i)⟩
  rw [← hi, free_le_iff hω]
  intro j
  rcases le_total j N with h | h
  · exact endpoint_le_window _ _ _ _ h
  · exact (hN j h).trans (endpoint_le_window _ _ _ _ (Nat.zero_le _))

def freeAbsMean (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) : ℝ :=
  absMean (iid μ) (freeScore p (price μ p) hm)

/-- Formula (3.5) for the free score, with no additional moment premises. -/
theorem free_estimates (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hm : 0 < m) :
    0 < weightSpread μ ∧ weightSpread μ ≤ freeAbsMean μ p hm ∧
    (∀ z : ℝ, (iid μ).real {ω | freeScore p (price μ p) hm ω ≤ -z * freeAbsMean μ p hm} ≤
      Real.exp (1 / 4) * Real.exp (-z / 16)) ∧
    1 / 34 ≤ (iid μ).real {ω | freeScore p (price μ p) hm ω ≤ -(freeAbsMean μ p hm / 4)} := by
  obtain ⟨he,hi,hs,-⟩ := freeScore_spec hμ hp hm
  exact ⟨weightSpread_pos hμ, (free_bounds hμ he hi).1, (free_bounds hμ he hi).2,
    free_mass_left hμ he hi hs⟩

/-- Formula (3.6), with numerical constant 4. -/
theorem endpoint_cost_bound (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hm : 0 < m)
    (hj : 0 ≤ j) {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η)
    (hmass : η ≤ (iid μ).real {ω | -h ≤ endpointValue ω p (price μ p) hm hj}) :
    cost μ p (price μ p) hm hj ≤ 4 * (h / η + freeAbsMean μ p hm / η ^ 2) := by
  obtain ⟨he,hi,-⟩ := freeScore_spec hμ hp hm
  exact cost_le_of_endpoint_mass hμ he hi hj hh hη hmass

/-- The other bound in (3.4), including the continuous shape section. -/
theorem cost_deficit (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hm : 0 < m)
    (hj : 0 ≤ j) : 0 ≤ (m : ℝ) * deficit μ p ((j : ℝ) / m) ∧
      (m : ℝ) * deficit μ p ((j : ℝ) / m) ≤ cost μ p (price μ p) hm hj := by
  have hm' : (0 : ℝ) < m := Int.cast_pos.mpr hm
  have hnon := div_nonneg (Int.cast_nonneg (R := ℝ) hj) hm'.le
  constructor
  · apply mul_nonneg hm'.le
    unfold deficit
    linarith only [le_price hμ hp hnon]
  have he := realShape_smul hμ m hm'.le ((j : ℝ)/m,1) ⟨hnon, zero_le_one⟩
  rw [show (m : ℝ) • (((j : ℝ)/m,1) : ℝ × ℝ) = ((j : ℝ), (m : ℝ)) by
    simp [Prod.smul_mk, mul_div_cancel₀ _ hm'.ne'],
    realShape_lattice hμ (j,m) ⟨hj,hm.le⟩] at he
  unfold deficit crossSection
  rw [mul_sub, mul_add, mul_left_comm (m : ℝ) p, mul_div_cancel₀ _ hm'.ne',
      ← he, mul_comm (m : ℝ) (price μ p)]
  exact cost_lower hμ p (price μ p) hm hj

end LPP.LowerTail
