import JumpLossProbability
import JumpSquareMoment
import JumpTailMean
import JumpScaleAdd

noncomputable section
open MeasureTheory Set LPP.Shape
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- At a maximizing time of the preferred negative mean, every prescribed
endpoint has a fixed positive loss probability. No assumption about
variance or localization is imposed. -/
theorem conditionB_record_endpoint_loss_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (D : ℝ) (hD : 0≤D) :
    ∃ p₀ : ℝ,0<p₀ ∧ ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D → ∀ T : ℕ,
      let b := LPP.Landscape.intercept (simplex μ) d
      let A := timeScale T (μ : Measure ℝᵒᵈ) b d
      2≤A → ∃ t≤T, timeScale t (μ : Measure ℝᵒᵈ) b d=A ∧
        ∀ y : Fin (t+1),
          p₀≤(Measure.infinitePi (fun _ : Site t => (μ : Measure ℝᵒᵈ))).real
            {ω | endpointScore y ω b d < -A/4} := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let ρ := 1/(18*(23+D))
  have hρ : 0<ρ := by unfold ρ;positivity
  obtain ⟨M,hM,hM'⟩ := square_moment_from_exp_tail ρ (Real.exp (1/2)) hρ (Real.exp_pos _).le
  let p₀ := min (1/2:ℝ) (1/(16*M))
  have hp₀ : 0<p₀ := lt_min (by norm_num) (by positivity)
  refine ⟨p₀,hp₀,?_⟩
  intro d hd' T
  let b := LPP.Landscape.intercept (simplex μ) d
  dsimp only
  intro hA2
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  have hA2' : 2≤A := hA2
  have hA : 0<A := by linarith only [hA2']
  obtain ⟨t,ht,hrecord⟩ := timeScale_attained T (μ : Measure ℝᵒᵈ) b d
  have hAt : timeScale t (μ : Measure ℝᵒᵈ) b d=A := by
    apply le_antisymm (timeScale_mono _ b d ht)
    have H := preferred_le_timeScale_sub t t le_rfl (μ : Measure ℝᵒᵈ) b d
    linarith only [H,hrecord]
  refine ⟨t,ht,hAt,?_⟩
  intro y
  let P : Measure (Site t → ℝᵒᵈ) := Measure.infinitePi fun _ : Site t => (μ : Measure ℝᵒᵈ)
  letI hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Site t => μ))
  let X (ω : Site t → ℝᵒᵈ) := max 0 (-endpointScore y ω b d)/A
  let E := {ω : Site t → ℝᵒᵈ | endpointScore y ω b d < -A/4}
  let G := highEndpoint y b d (A/4)
  have hE : MeasurableSet E := measurableSet_lt (endpoint_score_measurable y b d) measurable_const
  have hEq : G=Eᶜ := by ext ω; simp [G,E,highEndpoint,not_lt,neg_div]
  change p₀≤P.real E
  by_cases he : (1/2:ℝ)≤P.real E
  · exact (min_le_left _ _).trans he
  have hgood : (1/2:ℝ)≤P.real G := by
    rw [hEq,measureReal_compl hE,probReal_univ]
    linarith only [le_of_not_ge he]
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hXm : Measurable X := ((measurable_const.max (endpoint_score_measurable y b d).neg).div_const A)
  have hX0 (ω : Site t → ℝᵒᵈ) : 0≤X ω := div_nonneg (le_max_left _ _) hA.le
  let B := (t:ℝ)*(1+|b|+|d|)/A
  have hbound : ∀ᵐ ω ∂P,‖X ω‖≤B := by
    filter_upwards [@bounded_weights_ae t (μ : Measure ℝᵒᵈ) hdual hμ'] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (hX0 ω)]
    unfold X B
    apply div_le_div_of_nonneg_right _ hA.le
    exact max_le (by positivity) ((neg_le_abs _).trans (endpoint_abs_bound y ω b d hω))
  have hLp : MemLp X 2 P := MemLp.of_bound hXm.aestronglyMeasurable B hbound
  have hXabs : Measurable (fun ω => |X ω|) := by simpa only [Real.norm_eq_abs] using hXm.norm
  have hi : Integrable (fun ω => Real.exp (ρ/2*|X ω|)) P := by
    refine Integrable.of_bound ((measurable_const.mul hXabs).exp).aestronglyMeasurable
      (Real.exp (ρ/2*B)) ?_
    filter_upwards [hbound] with ω hw
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hw) (by positivity)
  have htail (z : ℝ) (hz : 1≤z) : P.real {ω | z < |X ω|}≤Real.exp (1/2)*Real.exp (-ρ*z) := by
    have hsub : {ω | z < |X ω|}⊆{ω | endpointScore y ω b d≤-z*A} := by
      intro ω hw
      change z < |X ω| at hw
      rw [abs_of_nonneg (hX0 ω)] at hw
      have H := (lt_div_iff₀ hA).mp hw
      rw [lt_max_iff] at H
      exact (H.resolve_left (not_lt_of_ge (by positivity))).le |> fun HH => by change endpointScore y ω b d≤-z*A; linarith only [HH]
    have ht0 := conditionB_slope_lower_tail y μ hμ d (A/4) (1/2) (z*A)
      (by positivity) (by norm_num) (by positivity) hgood
    change P.real {ω | endpointScore y ω b d≤-(z*A)}≤
      Real.exp (1/2-(z*A)/(4*(23+|b|+|d|)*(A/4/(1/2)+timeScale t (μ : Measure ℝᵒᵈ) b d/(1/2)^2))) at ht0
    rw [hAt] at ht0
    have hden : 4*(23+|b|+|d|)*(A/4/(1/2)+A/(1/2)^2)≤18*(23+D)*A := by
      norm_num
      nlinarith only [mul_le_mul_of_nonneg_right (show 23+|b|+|d|≤23+D by linarith only [hd']) hA.le]
    have HH : ρ*z≤(z*A)/(4*(23+|b|+|d|)*(A/4/(1/2)+A/(1/2)^2)) := by
      rw [show ρ*z=z*A/(18*(23+D)*A) by unfold ρ;field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have ht1 := ht0.trans (Real.exp_le_exp.mpr (show 1/2-_≤1/2-ρ*z by linarith only [HH]))
    rw [sub_eq_add_neg,Real.exp_add,←neg_mul] at ht1
    exact (measureReal_mono (μ := P) hsub).trans (by simpa only [neg_mul] using ht1)
  obtain ⟨hXi,h2⟩ := hM' P X hi hXm htail
  have hm : (1/2:ℝ)≤∫ ω,X ω ∂P := by
    have h := preferredNegMean_le_endpoint t (μ : Measure ℝᵒᵈ) b d y
    have H : A-1≤endpointNegMean t y (μ : Measure ℝᵒᵈ) b d := by linarith only [h,hrecord]
    unfold X
    rw [integral_div]
    change (1/2:ℝ)≤endpointNegMean t y (μ : Measure ℝᵒᵈ) b d/A
    apply (le_div_iff₀ hA).mpr
    linarith only [H,hA2']
  have hprob := record_loss_probability P X hXm hLp hm M hM h2
  have heq : {ω | (1/4:ℝ)<X ω}=E := by
    ext ω
    change (1/4:ℝ)<max 0 (-endpointScore y ω b d)/A ↔ endpointScore y ω b d< -A/4
    rw [lt_div_iff₀ hA,lt_max_iff]
    constructor
    · rintro (hh|hh)
      · exfalso;linarith only [hh,hA]
      · linarith only [hh]
    · intro hh
      exact Or.inr (by linarith only [hh])
  rw [heq] at hprob
  exact (min_le_right _ _).trans hprob

#print axioms conditionB_record_endpoint_loss_bounded
end KpzJumpAudit.FiniteLPP
