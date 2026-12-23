import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace KpzJumpAudit

/-- The square moment of an iid centered field summed over a deterministic
tube is at most the number of sites. This uses actual product independence. -/
theorem tube_second_moment {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) (hg : Measurable g)
    (hb : ∀ᵐ x ∂μ, |g x| ≤ 1) (hm : ∫ x,g x ∂μ = 0) (B : Finset ι) :
    let P := Measure.infinitePi fun _ : ι => μ
    let Y := fun ω : ι → α => ∑ v ∈ B,g (ω v)
    MemLp Y 2 P ∧ (∫ ω,(Y ω)^2 ∂P) ≤ B.card := by
  classical
  let P := Measure.infinitePi fun _ : ι => μ
  let X (v : ι) (ω : ι → α) := g (ω v)
  let Y (ω : ι → α) := ∑ v ∈ B,X v ω
  have hx (v : ι) : Measurable (X v) := hg.comp (measurable_pi_apply v)
  have hbp (v : ι) : ∀ᵐ ω ∂P, |X v ω|≤1 :=
    (measurePreserving_eval_infinitePi (fun _ : ι => μ) v).quasiMeasurePreserving.ae hb
  have hLp (v : ι) : MemLp (X v) 2 P := MemLp.of_bound (hx v).aestronglyMeasurable 1
    ((hbp v).mono fun ω h => by simpa only [Real.norm_eq_abs] using h)
  have hi (v w : ι) : Integrable (fun ω => X v ω * X w ω) P := by
    refine Integrable.of_bound ((hx v).mul (hx w)).aestronglyMeasurable 1 ?_
    filter_upwards [hbp v,hbp w] with ω h1 h2
    rw [Real.norm_eq_abs,abs_mul]
    nlinarith [abs_nonneg (X v ω),abs_nonneg (X w ω)]
  have hmean (v : ι) : ∫ ω,X v ω ∂P = 0 := by
    have he := measurePreserving_eval_infinitePi (fun _ : ι => μ) v
    have hy := integral_map_of_stronglyMeasurable he.measurable (μ := P) (f := g) hg.stronglyMeasurable
    rw [show P.map (Function.eval v) = μ from he.map_eq,hm] at hy
    exact hy.symm
  have hinde : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ => g) (fun _ => hg)
  have horth (v w : ι) (hne : v ≠ w) : ∫ ω,X v ω*X w ω ∂P = 0 := by
    have hh := (hinde.indepFun hne).integral_mul_eq_mul_integral (hx v).aestronglyMeasurable (hx w).aestronglyMeasurable
    simpa only [Pi.mul_apply,hmean v,hmean w,mul_zero] using hh
  refine ⟨memLp_finsetSum _ fun v _ => hLp v,?_⟩
  change (∫ ω,(Y ω)^2 ∂P) ≤ B.card
  simp only [Y,sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ fun v _ => integrable_finsetSum _ fun w _ => hi w v]
  calc
    _ ≤ ∑ _v ∈ B,(1:ℝ) := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [integral_finsetSum _ fun w _ => hi w v,Finset.sum_eq_single_of_mem v hv]
      · refine (integral_mono_ae (hi v v) (integrable_const 1) ?_).trans_eq (by simp)
        filter_upwards [hbp v] with ω he
        rw [← sq,← sq_abs]
        nlinarith [abs_nonneg (X v ω)]
      · exact fun w _ hw => horth w v hw
    _ = B.card := by simp

#print axioms tube_second_moment
end KpzJumpAudit
