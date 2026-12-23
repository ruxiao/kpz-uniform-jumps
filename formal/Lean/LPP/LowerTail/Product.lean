module

public import LPP.LowerTail.Prekopa
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The product representation in Lemma 3.2

The auxiliary law on the negative half-line has density `exp u`.
The product density and the joint quantile law below are proved from its
one-coordinate description, so the CDF theorem on p. 38 can be applied to
independent weights with those marginals.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace LPP.LowerTail

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ}

/-- Proved. The product density is `exp (∑ i, x i)` on the negative orthant. -/
theorem pi_negExp (hν : ν = (volume.restrict (Set.Iio (0 : ℝ))).withDensity
    (fun u => ENNReal.ofReal (Real.exp u))) (n : ℕ) :
    Measure.pi (fun _ : Fin n => ν) =
      (volume.restrict {x : Fin n → ℝ | ∀ i, x i < 0}).withDensity
        (fun x => ENNReal.ofReal (Real.exp (∑ i, x i))) := by
  let m := volume.restrict (Set.Iio (0 : ℝ))
  have hbase : volume.restrict {x : Fin n → ℝ | ∀ i, x i < 0} =
      Measure.pi (fun _ : Fin n => m) := by
    have he : {x : Fin n → ℝ | ∀ i, x i < 0} =
        Set.univ.pi (fun _ : Fin n => Set.Iio (0 : ℝ)) := by
      ext x
      simp
    rw [he, volume_pi, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), hbase, Measure.restrict_pi_pi]
  have hi : Integrable Real.exp m :=
    (integrableOn_exp_Iic 0).mono_set Set.Iio_subset_Iic_self
  have hj (i : Fin n) : Integrable Real.exp (m.restrict (s i)) := hi.integrableOn
  have hprod := Integrable.fintype_prod (f := fun _ => Real.exp) hj
  simp_rw [Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le),
    integral_fin_nat_prod_eq_prod (fun _ => Real.exp),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hν, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hj i) (.of_forall fun _ => (Real.exp_pos _).le)

/-- Proved. One-coordinate quantile laws suffice for the joint input to
`affineMax_cdf_logConcave`. -/
theorem hasQuantileLaw_pi {μ : Fin n → Measure ℝ} {φ : Fin n → ℝ → ℝ}
    (hν : ν = (volume.restrict (Set.Iio (0 : ℝ))).withDensity
      (fun u => ENNReal.ofReal (Real.exp u)))
    (hm : ∀ i, Measurable (φ i)) (hφ : ∀ i, ν.map (φ i) = μ i) :
    HasQuantileLaw (Measure.pi μ) id φ := by
  have hmap : Measurable (fun x : Fin n → ℝ => fun i => φ i (x i)) :=
    measurable_pi_iff.mpr fun i => (hm i).comp (measurable_pi_apply i)
  have hprod : (Measure.pi (fun _ : Fin n => ν)).map (fun x i => φ i (x i)) =
      Measure.pi μ := by
    rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
    simp_rw [hφ]
  intro B hB
  rw [Set.preimage_id, ← hprod, Measure.map_apply hmap hB, pi_negExp hν,
    withDensity_apply _ (hmap hB), Measure.restrict_restrict (hmap hB), Set.inter_comm]
  rfl

end LPP.LowerTail
