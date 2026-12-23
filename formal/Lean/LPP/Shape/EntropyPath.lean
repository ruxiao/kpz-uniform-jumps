module

public import LPP.Shape.Expectation
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic paths in the entropy bound

Proved for the departure weights on pp. 29–30. The set of departure sites
has cardinality equal to the number of steps. Summing the independent
centered weights on this set gives the one-path exponential moment bound.
A single path gives the lower bound for the mean and for the integer shape.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace LPP

variable {x y u : Site} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The final vertex is omitted, including on a path of length zero. -/
def Path.departureSites : {x y : Site} → Path x y → Finset Site
  | _, _, .nil _ => ∅
  | x, _, .cons _ p => insert x p.departureSites

theorem Path.layer_le_of_mem_departureSites (p : Path x y) {v : Site}
    (hv : v ∈ p.departureSites) : layer x ≤ layer v := by
  induction p with
  | nil => simp [departureSites] at hv
  | cons e p ih =>
    rw [departureSites, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact le_rfl
    · exact (layer_mono e.le).trans (ih hv)

theorem Path.notMem_departureSites {z : Site} (p : Path z y) (e : Step x z) :
    x ∉ p.departureSites := by
  intro hx
  have h := p.layer_le_of_mem_departureSites hx
  rw [e.layer_eq] at h
  omega

theorem Path.card_departureSites (p : Path x y) :
    p.departureSites.card = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [departureSites, Finset.card_insert_of_notMem (p.notMem_departureSites e), ih, length]

theorem Path.departure_eq_sum_sites (p : Path x y) (ω : Site → ℝ) :
    p.departure ω = ∑ v ∈ p.departureSites, ω v := by
  induction p with
  | nil => simp [departureSites]
  | cons e p ih =>
    rw [departureSites, Finset.sum_insert (p.notMem_departureSites e), departure_cons, ih]

theorem iid_mean_weight (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : Site) :
    (∫ ω, ω v ∂iid μ) = ∫ x, x ∂μ := by
  have h := measurePreserving_eval_infinitePi (fun _ : Site ↦ μ) v
  have he := integral_map_of_stronglyMeasurable h.measurable
    (μ := iid μ) (f := id) stronglyMeasurable_id
  rw [show (iid μ).map (Function.eval v) = μ from h.map_eq] at he
  exact he.symm

variable (hμ : ConditionB μ)

include hμ

theorem ConditionB.integrable_weight (v : Site) : Integrable (fun ω ↦ ω v) (iid μ) :=
  Integrable.of_mem_Icc 0 1 (measurable_pi_apply _).aemeasurable
    (hμ.ae_weights.mono fun _ h ↦ h v)

theorem ConditionB.integrable_departure (p : Path x y) :
    Integrable (fun ω ↦ p.departure ω) (iid μ) :=
  Integrable.of_mem_Icc 0 p.length p.measurable_departure.aemeasurable
    (hμ.ae_weights.mono fun _ h ↦ p.departure_mem_Icc h)

theorem Path.integral_departure (p : Path x y) :
    (∫ ω, p.departure ω ∂iid μ) = ((layer y - layer x : ℤ) : ℝ) * (∫ r, r ∂μ) := by
  simp_rw [p.departure_eq_sum_sites]
  rw [integral_finsetSum _ (fun v _ ↦ hμ.integrable_weight v)]
  simp [iid_mean_weight, card_departureSites, ← p.length_eq]

/-- Hoeffding's lemma for the sum along a fixed path, in the normalization of p. 29. -/
theorem Path.subgaussian_departure (p : Path x y) :
    HasSubgaussianMGF (fun ω ↦ p.departure ω -
      ((layer y - layer x : ℤ) : ℝ) * (∫ r, r ∂μ)) ((p.length : ℝ≥0) / 4) (iid μ) := by
  let X (v : Site) (ω : Site → ℝ) := ω v - ∫ r, r ∂μ
  have hi : iIndepFun X (iid μ) :=
    iIndepFun_infinitePi (P := fun _ : Site ↦ μ) (X := fun _ r ↦ r - ∫ z, z ∂μ)
      (fun _ ↦ measurable_id.sub measurable_const)
  have hX (v : Site) : HasSubgaussianMGF (X v) (1/4) (iid μ) := by
    have h := hasSubgaussianMGF_of_mem_Icc (X := fun ω : Site → ℝ ↦ ω v)
      (measurable_pi_apply _).aemeasurable (hμ.ae_weights.mono fun _ h ↦ h v)
    rw [iid_mean_weight] at h
    norm_num at h
    exact h
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hi (s := p.departureSites)
    (c := fun _ ↦ 1 / 4) (fun v _ ↦ hX v)
  rw [Finset.sum_const, nsmul_eq_mul, card_departureSites, mul_one_div] at hs
  refine hs.congr (ae_of_all _ fun ω ↦ ?_)
  simp [X, Finset.sum_sub_distrib, p.departure_eq_sum_sites,
    card_departureSites, ← p.length_eq]

namespace Shape

theorem mean_le_meanPassage (h : x ≤ y) :
    ((layer y - layer x : ℤ) : ℝ) * (∫ r, r ∂μ) ≤ meanPassage μ h := by
  obtain ⟨p⟩ := Path.nonempty_iff.mpr h
  rw [← p.integral_departure hμ]
  exact integral_mono (hμ.integrable_departure p) (hμ.integrable_passage h)
    fun ω ↦ p.departure_le ω

theorem mean_le_shape (hu : 0 ≤ u) :
    (layer u : ℝ) * (∫ x, x ∂μ) ≤ g μ hu := by
  have hl := mean_le_meanPassage hμ hu
  have hu' := expected_div_le_shape hμ hu (n := 1) one_ne_zero
  simp only [expected, one_smul, Nat.cast_one, div_one] at hu'
  simpa [layer] using hl.trans hu'

end Shape
end LPP
