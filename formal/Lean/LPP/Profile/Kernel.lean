module

public import LPP.LowerTail.SteinDensity
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# The two-site kernel of (4.6), pp. 52 and 55

A pair of independent weights X,Y determines the half-open square [X,Y)².
Its coverage probability is the kernel. This gives an integral identity
without choosing or differentiating a density.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LPP.Profile

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The kernel of the two-site measure (4.6). -/
def KF (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : ℝ) : ℝ :=
  cdf μ (min u v) * (1 - cdf μ (max u v))

theorem KF_symm (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : ℝ) :
    KF μ u v = KF μ v u := by rw [KF, KF, min_comm, max_comm]

theorem KF_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : ℝ) :
    0 ≤ KF μ u v :=
  mul_nonneg (cdf_nonneg ..) (sub_nonneg.mpr (cdf_le_one ..))

theorem KF_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : ℝ) :
    KF μ u v ≤ 1 :=
  (mul_le_of_le_one_right (cdf_nonneg ..) (sub_le_self _ (cdf_nonneg ..))).trans
    (cdf_le_one ..)

theorem KF_continuous (hμ : ConditionB μ) :
    Continuous (fun p : ℝ × ℝ => KF μ p.1 p.2) :=
  (hμ.continuous_cdf.comp (continuous_fst.min continuous_snd)).mul
    (continuous_const.sub (hμ.continuous_cdf.comp (continuous_fst.max continuous_snd)))

theorem KF_pos (hμ : ConditionB μ) {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) : 0 < KF μ u v :=
  mul_pos (hμ.cdf_mem_Ioo (show min u v ∈ Ioo (0:ℝ) 1 from
    ⟨lt_min hu.1 hv.1, (min_le_left ..).trans_lt hu.2⟩)).1
    (sub_pos.mpr (hμ.cdf_mem_Ioo (show max u v ∈ Ioo (0:ℝ) 1 from
      ⟨hu.1.trans_le (le_max_left ..), max_lt hu.2 hv.2⟩)).2)

def square (p : ℝ × ℝ) : Set (ℝ × ℝ) := Ico p.1 p.2 ×ˢ Ico p.1 p.2

theorem measurableSet_square (p : ℝ × ℝ) : MeasurableSet (square p) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem mem_square_iff (p z : ℝ × ℝ) :
    z ∈ square p ↔ p ∈ Iic (min z.1 z.2) ×ˢ Ioi (max z.1 z.2) := by
  simp only [square, mem_prod, mem_Ico, mem_Iic, mem_Ioi, le_min_iff, max_lt_iff]
  tauto

theorem KF_square (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v : ℝ) :
    (μ.prod μ).real {p | (u,v) ∈ square p} = KF μ u v := by
  have he : {p | (u,v) ∈ square p} = Iic (min u v) ×ˢ Ioi (max u v) :=
    Set.ext fun p => mem_square_iff p (u,v)
  rw [he, measureReal_prod_prod, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    KF, cdf_eq_real, cdf_eq_real]

theorem measurable_square_relation :
    MeasurableSet {a : (ℝ × ℝ) × (ℝ × ℝ) | a.2 ∈ square a.1} := by
  simp only [square, mem_prod, mem_Ico, ofPred_and]
  exact ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))

/-- Integration against the kernel is averaging over a random square.
The test can be signed, with arbitrary integrable dependence on both inputs. -/
theorem integral_square (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ρ : Measure (ℝ × ℝ)} [SFinite ρ] {g : ℝ × ℝ → ℝ} (hg : Integrable g ρ) :
    (∫ p, ∫ z in square p, g z ∂ρ ∂μ.prod μ) = ∫ z, KF μ z.1 z.2 * g z ∂ρ := by
  let S := {a : (ℝ × ℝ) × (ℝ × ℝ) | a.2 ∈ square a.1}
  let f := S.indicator (fun a => g a.2)
  have hi : Integrable f ((μ.prod μ).prod ρ) :=
    (hg.comp_snd (μ.prod μ)).indicator measurable_square_relation
  calc
    _ = ∫ p, ∫ z, f (p,z) ∂ρ ∂μ.prod μ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [← integral_indicator (measurableSet_square p)]
      rfl
    _ = ∫ z, ∫ p, f (p,z) ∂μ.prod μ ∂ρ := (integral_prod f hi).symm.trans (integral_prod_symm f hi)
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change (∫ p, {p | z ∈ square p}.indicator (fun _ => g z) p ∂μ.prod μ) = _
      have hs : MeasurableSet {p | z ∈ square p} :=
        measurable_square_relation.preimage (measurable_id.prodMk measurable_const)
      rw [integral_indicator_const _ hs, smul_eq_mul, KF_square]

end LPP.Profile
