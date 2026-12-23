module

public import LPP.LowerTail.PathMassSites
public import LPP.LowerTail.SteinKernel
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stein mass on the first antidiagonals, pp. 40–41

The single-site Laplace transform is smaller than a quarter at some
positive argument. The sets of the first `m` vertices number at most
`2^m`, so a single exceptional event suffices for all terminals and paths.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
  {m : ℤ} {c L : ℝ} {ω : Site → ℝ}

/-- Some candidate set of initial vertices carries less than `c m` total mass. -/
def pathMassBad (m : ℤ) (c : ℝ) : Set (Site → ℝ) :=
  ⋃ S ∈ initialSiteSets m.toNat 0, {ω | ∑ v ∈ S, hμ.steinTau (ω v) < c * m}

theorem measurableSet_pathMassBad (m : ℤ) (c : ℝ) : MeasurableSet (pathMassBad hμ m c) :=
  (initialSiteSets m.toNat 0).measurableSet_biUnion fun S _ => measurableSet_lt
    (S.measurable_sum fun v _ => hμ.measurable_steinTau.comp (measurable_pi_apply v))
    measurable_const

theorem integral_exp_neg_steinTau_sum (S : Finset Site) (L : ℝ) :
    (∫ ω, Real.exp (-L * ∑ v ∈ S, hμ.steinTau (ω v)) ∂iid μ) =
      (∫ x, Real.exp (-L * hμ.steinTau x) ∂μ) ^ S.card := by
  let X := fun v : Site => fun ω : Site → ℝ => hμ.steinTau (ω v)
  have hi : iIndepFun X (iid μ) :=
    iIndepFun_infinitePi (P := fun _ : Site => μ) (X := fun _ => hμ.steinTau)
      (fun _ => hμ.measurable_steinTau)
  have hx (v : Site) : Measurable (X v) := hμ.measurable_steinTau.comp (measurable_pi_apply v)
  have he (v : Site) : mgf (X v) (iid μ) (-L) = ∫ x, Real.exp (-L * hμ.steinTau x) ∂μ := by
    have hv := measurePreserving_eval_infinitePi (fun _ : Site => μ) v
    have hy := integral_map_of_stronglyMeasurable hv.measurable (μ := iid μ)
      (f := fun x => Real.exp (-L * hμ.steinTau x))
      (measurable_const.mul hμ.measurable_steinTau).exp.stronglyMeasurable
    rw [show (iid μ).map (Function.eval v) = μ from hv.map_eq] at hy
    exact hy.symm
  have h := hi.mgf_sum (t := -L) hx S
  simp_rw [he, Finset.prod_const] at h
  simpa only [mgf, Finset.sum_apply, X] using h

theorem steinTau_sum_lower_tail (hL : 0 < L)
    (ht : (∫ x, Real.exp (-L * hμ.steinTau x) ∂μ) ≤ 1 / 4) (S : Finset Site) (a : ℝ) :
    Real.exp (-L * a) * (iid μ).real {ω | ∑ v ∈ S, hμ.steinTau (ω v) < a} ≤
      (1 / 4 : ℝ) ^ S.card := by
  let X (ω : Site → ℝ) := Real.exp (-L * ∑ v ∈ S, hμ.steinTau (ω v))
  have hx : Measurable X :=
    (measurable_const.mul (S.measurable_sum fun v _ =>
      hμ.measurable_steinTau.comp (measurable_pi_apply v))).exp
  have hi : Integrable X (iid μ) := by
    refine Integrable.of_bound hx.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    unfold X
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le)
      (Finset.sum_nonneg fun _ _ => hμ.steinTau_nonneg _)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hi (Real.exp (-L * a))
  refine le_trans ?_ (hm.trans ((integral_exp_neg_steinTau_sum hμ S L).le.trans
    (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) ht _)))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le
  intro ω hω
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hω) (neg_nonpos.mpr hL.le))

private theorem exp_path_rate (hL : 0 < L) (n : ℕ) :
    (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n =
      Real.exp (-L * (Real.log 2 / 2 / L * n)) * Real.exp (-(Real.log 2 / 2) * n) := by
  rw [← mul_pow, ← Real.exp_add, show -L * (Real.log 2 / 2 / L * n) +
      -(Real.log 2 / 2) * n = (n : ℝ) * -Real.log 2 by
        rw [← mul_assoc, neg_mul, mul_div_cancel₀ _ hL.ne']
        ring, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- A single exponentially small exceptional set, uniform over path choices. -/
theorem pathMassBad_le (hL : 0 < L)
    (ht : (∫ x, Real.exp (-L * hμ.steinTau x) ∂μ) ≤ 1 / 4) (hm : 0 < m) :
    (iid μ).real (pathMassBad hμ m (Real.log 2 / 2 / L)) ≤ Real.exp (-(Real.log 2 / 2) * m) := by
  let a : ℝ := Real.log 2 / 2 / L * m
  let A := initialSiteSets m.toNat 0
  let E := fun S : Finset Site => {ω : Site → ℝ | ∑ v ∈ S, hμ.steinTau (ω v) < a}
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-L * a))
  calc
    _ ≤ Real.exp (-L * a) * ∑ S ∈ A, (iid μ).real (E S) :=
      mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le A E) (Real.exp_pos _).le
    _ ≤ ∑ _S ∈ A, (1 / 4 : ℝ) ^ m.toNat := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      simpa only [(initialSiteSets_spec hS).1] using steinTau_sum_lower_tail hμ hL ht S a
    _ ≤ (2 : ℝ) ^ m.toNat * (1 / 4 : ℝ) ^ m.toNat := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_initialSiteSets_le m.toNat 0
    _ = _ := by
      rw [exp_path_rate hL, ← Int.cast_natCast, Int.toNat_of_nonneg hm.le]

theorem exists_pathMass (hμ : ConditionB μ) :
    ∃ c₀ c : ℝ, 0 < c₀ ∧ 0 < c ∧ ∀ m : ℤ, 0 < m →
      (iid μ).real (pathMassBad hμ m c₀) ≤ Real.exp (-c * m) := by
  obtain ⟨L, hL, ht⟩ := hμ.exists_steinTau_laplace
  have h : 0 < Real.log 2 / 2 := half_pos (Real.log_pos (by norm_num))
  exact ⟨_, _, div_pos h hL, h, fun _ hm => pathMassBad_le hμ hL ht.le hm⟩

/-- Outside the exceptional set, each piece from zero ending on row `m-1`
visits `m` sites in the first `m` antidiagonals with total mass at least `c m`.
The endpoint is included if it lies on the last of these antidiagonals. -/
theorem pathMass_of_notMem (hm : 0 < m) (hω : ω ∉ pathMassBad hμ m c)
    {y : Site} (a : Path 0 y) (hy : y.2 = m - 1) :
    ∃ S : Finset Site, S.card = m.toNat ∧
      (∀ v ∈ S, a.Visits v ∧ 0 ≤ v.2 ∧ v.2 < m ∧ 0 ≤ layer v ∧ layer v < m) ∧
      c * m ≤ ∑ v ∈ S, hμ.steinTau (ω v) := by
  have hn : m.toNat ≤ a.length + 1 := by
    have he := a.length_eq
    have hx : 0 ≤ y.1 := a.le.1
    simp only [layer, Prod.fst_zero, Prod.snd_zero] at he
    omega
  obtain ⟨S, hS, hv⟩ := exists_initialSiteSet a hn
  obtain ⟨hc, hl⟩ := initialSiteSets_spec hS
  refine ⟨S, hc, ?_, ?_⟩
  · intro v h
    have hvisit := hv v h
    obtain ⟨u, w, -⟩ := hvisit
    have hu : 0 ≤ v.2 := u.le.2
    have hw : v.2 ≤ y.2 := w.le.2
    have hv' := hl v h
    rw [show layer 0 = 0 by rfl, zero_add, Int.toNat_of_nonneg hm.le] at hv'
    exact ⟨hv v h, hu, by omega, hv'⟩
  · exact le_of_not_gt fun h => hω (mem_iUnion.mpr ⟨S, mem_iUnion.mpr ⟨hS, h⟩⟩)

/-- A nonnegative summand which dominates the Stein weight on the visited
sites inherits the mass bound on any finite window covering those sites. -/
theorem pathMass_le_sum (hm : 0 < m) (hω : ω ∉ pathMassBad hμ m c)
    {y : Site} (a : Path 0 y) (hy : y.2 = m - 1) {B : Finset Site} {f : Site → ℝ}
    (hB : ∀ v, a.Visits v → 0 ≤ v.2 → v.2 < m → 0 ≤ layer v → layer v < m → v ∈ B)
    (hn : ∀ v ∈ B, 0 ≤ f v) (hf : ∀ v ∈ B, a.Visits v → hμ.steinTau (ω v) ≤ f v) :
    c * m ≤ ∑ v ∈ B, f v := by
  obtain ⟨S, -, hS, hs⟩ := pathMass_of_notMem hμ hm hω a hy
  have hsub : S ⊆ B := by
    intro v hv
    obtain ⟨ha, h₁, h₂, h₃, h₄⟩ := hS v hv
    exact hB v ha h₁ h₂ h₃ h₄
  exact hs.trans ((Finset.sum_le_sum fun v hv => hf v (hsub hv) (hS v hv).1).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ => hn v hv))

end LPP.LowerTail
