import JumpVarianceFubini

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

/-- The integrand produced by a fresh inserted vertex of centered
weight u, at an old competition value x. -/
def insertionGain (u x s : ℝ) : ℝ :=
  if s+x≤0 then max 0 (u+s+x) else 0

theorem insertionGain_triangle (u x s : ℝ) :
    insertionGain u x s=varianceTriangle (max 0 u) (s+x) := by
  unfold insertionGain varianceTriangle
  by_cases hs : s+x≤0
  · rw [if_pos hs,if_neg (not_lt.mpr hs),max_eq_left hs,sub_zero,sub_zero]
    by_cases hu : 0≤u
    · rw [max_eq_right hu]; congr 1;ring
    · rw [max_eq_left (le_of_not_ge hu),max_eq_left (by linarith : u+s+x≤0)]
      simp [max_eq_left hs]
  · have hp : 0<s+x := lt_of_not_ge hs
    rw [if_neg hs,if_pos hp,max_eq_right hp.le,max_eq_right (by linarith only [hp,le_max_left (0:ℝ) u])]
    ring

theorem insertionGain_integral (u x : ℝ) : (∫ s, insertionGain u x s)=(max 0 u)^2/2 := by
  simp_rw [insertionGain_triangle]
  rw [(measurePreserving_add_right volume x).integral_comp (MeasurableEquiv.addRight x).measurableEmbedding]
  exact varianceTriangle_integral _

theorem insertionGain_integrable (u x : ℝ) : Integrable (insertionGain u x) volume := by
  change Integrable (fun s => insertionGain u x s) volume
  simp_rw [insertionGain_triangle]
  have hh : Integrable ((varianceTriangle (max 0 u)) ∘ (fun s : ℝ => s+x)) volume :=
    (measurePreserving_add_right (volume : Measure ℝ) x).integrable_comp_of_integrable (varianceTriangle_integrable (max 0 u))
  change Integrable ((varianceTriangle (max 0 u)) ∘ (fun s : ℝ => s+x)) volume
  exact hh

theorem insertionGain_prod_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (U X : Ω → ℝ) (hU : Measurable U) (hX : Measurable X)
    (hU2 : Integrable (fun ω => (max 0 (U ω))^2) P) :
    Integrable (fun z : Ω × ℝ => insertionGain (U z.1) (X z.1) z.2) (P.prod volume) := by
  have hm : Measurable (fun z : Ω×ℝ => insertionGain (U z.1) (X z.1) z.2) := by
    unfold insertionGain
    have hs := measurable_snd.add (hX.comp measurable_fst)
    exact Measurable.ite (measurableSet_le hs measurable_const)
      (measurable_const.max (((hU.comp measurable_fst).add measurable_snd).add (hX.comp measurable_fst))) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun ω => insertionGain_integrable (U ω) (X ω),?_⟩
  have he : (fun ω => ∫ s, ‖insertionGain (U ω) (X ω) s‖) = fun ω => (max 0 (U ω))^2/2 := by
    ext ω
    have hn (s : ℝ) : 0 ≤ insertionGain (U ω) (X ω) s := by rw [insertionGain_triangle];exact varianceTriangle_nonneg _ _
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact insertionGain_integral _ _
  rw [he]
  exact hU2.div_const 2

theorem insertionGain_average {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (U X : Ω → ℝ) (hU : Measurable U) (hX : Measurable X)
    (hU2 : Integrable (fun ω => (max 0 (U ω))^2) P) :
    (∫ s : ℝ, ∫ ω, insertionGain (U ω) (X ω) s ∂P)=(∫ ω, (max 0 (U ω))^2 ∂P)/2 := by
  rw [← integral_integral_swap (f := fun ω s => insertionGain (U ω) (X ω) s)
    (insertionGain_prod_integrable P U X hU hX hU2)]
  simp_rw [insertionGain_integral]
  exact integral_div _ _

/-- The integration step (16.2) => variance increase. Crucially the
pointwise comparison remains an explicit hypothesis, to be proved
from the actual predictable insertion construction. -/
theorem variance_increase_of_triangle_comparison {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X Y U : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    (hX2 : Integrable (fun ω => X ω^2) P) (hY2 : Integrable (fun ω => Y ω^2) P)
    (hU2 : Integrable (fun ω => (max 0 (U ω))^2) P)
    (H : ∀ᵐ s : ℝ ∂volume, (∫ ω, insertionGain (U ω) (X ω) s ∂P)≤
       (∫ ω, varianceTriangle (Y ω) s ∂P)-(∫ ω, varianceTriangle (X ω) s ∂P)) :
    (∫ ω, (max 0 (U ω))^2 ∂P)≤(∫ ω, Y ω^2 ∂P)-(∫ ω, X ω^2 ∂P) := by
  have hiX : Integrable (fun s => ∫ ω,varianceTriangle (X ω) s ∂P) volume := (varianceTriangle_prod_integrable P X hX hX2).integral_prod_right
  have hiY : Integrable (fun s => ∫ ω,varianceTriangle (Y ω) s ∂P) volume := (varianceTriangle_prod_integrable P Y hY hY2).integral_prod_right
  have hiU : Integrable (fun s => ∫ ω,insertionGain (U ω) (X ω) s ∂P) volume := (insertionGain_prod_integrable P U X hU hX hU2).integral_prod_right
  have h := integral_mono_ae hiU (hiY.sub hiX) H
  change (∫ s : ℝ, ∫ ω, insertionGain (U ω) (X ω) s ∂P)≤(∫ s : ℝ, (∫ ω,varianceTriangle (Y ω) s ∂P)-(∫ ω,varianceTriangle (X ω) s ∂P)) at h
  rw [integral_sub hiY hiX,varianceTriangle_average P Y hY hY2,varianceTriangle_average P X hX hX2,
    insertionGain_average P U X hU hX hU2] at h
  linarith only [h]

#print axioms insertionGain_average
#print axioms variance_increase_of_triangle_comparison
end KpzJumpAudit
