module

public import LPP.Shape.EntropyPath
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Independent sums in a strip of height one

Proved under (B). On p. 30 the manuscript uses the central limit theorem
for the difference of two independent path scores. Here we use the same
two paths and prove the lower bound on the first absolute moment from
the variance and the exponential moment bound at inverse square-root scale.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

noncomputable section

namespace LPP

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y z w : Site}

theorem ConditionB.variance_pos (hμ : ConditionB μ) : 0 < variance id μ := by
  refine (variance_nonneg id μ).lt_of_ne ?_
  intro he
  have hb : ∀ᵐ r ∂μ, r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hμ.support]
    exact Measure.support_mem_ae
  have hae := ae_eq_integral_of_variance_eq_zero
    (memLp_of_bounded (f := id) hb measurable_id.aestronglyMeasurable 2) he.symm
  have hsub : μ.support ⊆ {∫ r, r ∂μ} :=
    Measure.support_subset_of_isClosed isClosed_singleton hae
  rw [hμ.support] at hsub
  have h₀ := Set.mem_singleton_iff.mp (hsub (Set.left_mem_Icc.mpr zero_le_one))
  have h₁ := Set.mem_singleton_iff.mp (hsub (Set.right_mem_Icc.mpr zero_le_one))
  exact zero_ne_one (h₀.trans h₁.symm)

private theorem iid_independent (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun v : Site ↦ fun ω : Site → ℝ ↦ ω v) (iid μ) :=
  iIndepFun_infinitePi (P := fun _ : Site ↦ μ) (X := fun _ ↦ id) (fun _ ↦ measurable_id)

/-- Independence only requires disjointness of the departure sites. -/
theorem Path.indepFun_departure (p : Path x y) (q : Path z w)
    (hd : Disjoint p.departureSites q.departureSites) :
    IndepFun (fun ω ↦ p.departure ω) (fun ω ↦ q.departure ω) (iid μ) := by
  have hi := (iid_independent μ).indepFun_finset _ _ hd (fun v ↦ measurable_pi_apply v)
  have hsum (s : Finset Site) : Measurable (fun f : s → ℝ ↦ ∑ v, f v) := by fun_prop
  have h := hi.comp (hsum _) (hsum _)
  simpa only [Function.comp_def, Finset.sum_coe_sort, departure_eq_sum_sites] using h

variable (hμ : ConditionB μ)

include hμ

theorem Path.memLp_departure (p : Path x y) : MemLp (fun ω ↦ p.departure ω) 2 (iid μ) :=
  memLp_of_bounded (hμ.ae_weights.mono fun _ h ↦ p.departure_mem_Icc h)
    p.measurable_departure.aestronglyMeasurable _

theorem Path.variance_departure (p : Path x y) :
    variance (fun ω ↦ p.departure ω) (iid μ) = p.length * variance id μ := by
  let X (v : Site) (ω : Site → ℝ) := ω v
  have hX (v : Site) : MemLp (X v) 2 (iid μ) :=
    memLp_of_bounded (hμ.ae_weights.mono fun _ h ↦ h v)
      (measurable_pi_apply _).aestronglyMeasurable _
  have hV (v : Site) : variance (X v) (iid μ) = variance id μ :=
    (measurePreserving_eval_infinitePi (fun _ : Site ↦ μ) v).variance_fun_comp
      measurable_id.aemeasurable
  have he : (fun ω ↦ p.departure ω) = ∑ v ∈ p.departureSites, X v := by
    funext ω
    rw [Finset.sum_apply, p.departure_eq_sum_sites]
  rw [he, IndepFun.variance_sum (fun v _ ↦ hX v)
    (fun _ _ _ _ hv ↦ (iid_independent μ).indepFun hv)]
  simp [hV, p.card_departureSites]

theorem Path.variance_departure_sub (p : Path x y) (q : Path z w)
    (hd : Disjoint p.departureSites q.departureSites) :
    variance (fun ω ↦ p.departure ω - q.departure ω) (iid μ) =
      (p.length + (q.length : ℝ)) * variance id μ := by
  have hi := p.indepFun_departure (μ := μ) q hd
  have h := hi.neg_right.variance_fun_add (p.memLp_departure hμ) (q.memLp_departure hμ).neg
  rw [variance_neg, p.variance_departure hμ, q.variance_departure hμ, ← add_mul] at h
  simpa only [Pi.neg_apply, sub_eq_add_neg] using h

theorem Path.subgaussian_departure_sub (p : Path x y) (q : Path z w)
    (hd : Disjoint p.departureSites q.departureSites) (hl : p.length = q.length) :
    HasSubgaussianMGF (fun ω ↦ p.departure ω - q.departure ω)
      ((p.length : ℝ≥0) / 2) (iid μ) := by
  have hi := p.indepFun_departure (μ := μ) q hd
  have hp := p.subgaussian_departure hμ
  have hq := q.subgaussian_departure hμ
  rw [← p.length_eq] at hp
  rw [← q.length_eq, ← hl] at hq
  have h := hp.sub_of_indepFun hq
    (hi.comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const))
  have he : (p.length : ℝ≥0) / 4 + p.length / 4 = p.length / 2 := by
    rw [← add_div, ← two_mul]
    ring
  simpa only [he, sub_sub_sub_cancel_right] using h

end LPP

namespace LPP.Shape

private theorem scaled_sq_bound (x : ℝ) {t : ℝ} (ht : 0 ≤ t) {a : ℝ} (ha : 0 ≤ a) :
    a * (t ^ 2 * x ^ 2) ≤ a ^ 2 * (t * |x|) + 6 * (exp (t * x) + exp (-t * x)) := by
  have h₁ := (pow_div_factorial_le_exp |t * x| (abs_nonneg _) 3).trans (exp_abs_le _)
  norm_num [Nat.factorial, abs_mul, abs_of_nonneg ht] at h₁
  rw [neg_mul, ← sq_abs x]
  have hy := mul_nonneg ht (abs_nonneg x)
  linarith only [h₁, mul_nonneg hy (sq_nonneg (a - t * |x|)), mul_nonneg ha (sq_nonneg (t * |x|))]

/-- A variance lower bound and subgaussian upper bound at the same scale
give a first absolute moment lower bound at that scale. -/
theorem abs_moment_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℝ} (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (X : Ω → ℝ), 0 < n →
      HasSubgaussianMGF X ((n : ℝ≥0) / 2) P →
      2 * v * n ≤ variance X P → c * √(n : ℝ) ≤ ∫ ω, |X ω| ∂P := by
  let b := exp (1 / 4)
  let a := 12 * b / v
  have hb : 0 < b := exp_pos _
  have ha : 0 < a := div_pos (by positivity) hv
  have hav : a * v = 12 * b := div_mul_cancel₀ _ hv.ne'
  refine ⟨12 * b / a ^ 2, by positivity, ?_⟩
  intro n X hn hX hV
  let t := (√(n : ℝ))⁻¹
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 < t := inv_pos.mpr (sqrt_pos.mpr hn')
  have htn : t ^ 2 * n = 1 := by
    unfold t
    rw [inv_pow, sq_sqrt hn'.le, inv_mul_cancel₀ hn'.ne']
  have hmg (r : ℝ) (hr : r ^ 2 = t ^ 2) :
      (∫ ω, exp (r * X ω) ∂P) ≤ b := by
    refine (hX.mgf_le r).trans_eq ?_
    unfold b
    congr 1
    push_cast
    rw [hr]
    linarith only [htn]
  have hX₂ : MemLp X 2 P := by simpa using hX.memLp 2
  have hsq : 2 * v ≤ ∫ ω, t ^ 2 * X ω ^ 2 ∂P := by
    rw [integral_const_mul]
    calc
      _ = t ^ 2 * (2 * v * n) := by rw [mul_left_comm, htn, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hV.trans (variance_le_expectation_sq hX₂.aestronglyMeasurable)) (sq_nonneg _)
  have hi := hX.integrable.abs
  have hJ := (hX.integrable_exp_mul t).add (hX.integrable_exp_mul (-t))
  have hI := (hi.const_mul t).const_mul (a ^ 2)
  have hs : a * (2 * v) ≤
      ∫ ω, a ^ 2 * (t * |X ω|) + 6 * (exp (t * X ω) + exp (-t * X ω)) ∂P := by
    refine (mul_le_mul_of_nonneg_left hsq ha.le).trans ?_
    rw [← integral_const_mul]
    exact integral_mono ((hX₂.integrable_sq.const_mul _).const_mul _)
      (hI.add (hJ.const_mul _)) fun ω ↦ scaled_sq_bound (X ω) ht.le ha.le
  have hJ' : Integrable (fun ω ↦ exp (t * X ω) + exp (-t * X ω)) P := hJ
  rw [integral_add hI (hJ'.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add (hX.integrable_exp_mul _) (hX.integrable_exp_mul _)] at hs
  rw [← le_div_iff₀ (sqrt_pos.mpr hn'), div_le_iff₀ (sq_pos_of_pos ha),
    div_eq_inv_mul, mul_comm _ (a ^ 2)]
  change 12 * b ≤ a ^ 2 * (t * (∫ ω, |X ω| ∂P))
  linarith only [hs, hav, hmg t rfl, hmg (-t) (neg_sq _)]

end LPP.Shape
