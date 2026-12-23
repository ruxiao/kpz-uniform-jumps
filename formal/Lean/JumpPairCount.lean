import JumpPairTheorem
import JumpUniformJumpCount

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem count_map₂_le {f g : ℝ → ℝ} (hf : LocalJumpStep f) (hg : LocalJumpStep g)
    (φ : ℝ → ℝ → ℝ) (a b : ℝ) :
    jumpCount (fun x => φ (f x) (g x)) a b ≤ jumpCount f a b + jumpCount g a b := by
  rw [(hf.map₂ hg φ).jumpCount_eq, hf.jumpCount_eq, hg.jumpCount_eq]
  refine (Set.ncard_le_ncard ?_ ((hf.jumps a b).union (hg.jumps a b))).trans (Set.ncard_union_le _ _)
  rintro x ⟨hx,h⟩
  by_contra he
  have h₁ : ContinuousAt f x := by_contra fun hn => he (Or.inl ⟨hx,hn⟩)
  have h₂ : ContinuousAt g x := by_contra fun hn => he (Or.inr ⟨hx,hn⟩)
  apply h
  refine (continuousAt_const (y := φ (f x) (g x))).congr_of_eventuallyEq ?_
  filter_upwards [hf.locally_constant h₁,hg.locally_constant h₂] with t ht ht'
  rw [ht,ht']

theorem count_reflected_le {f : ℝ → ℝ} (hm : Monotone f) (h : LocalJumpStep f) (a b : ℝ) :
    jumpCount (fun r => Function.leftLim f (-r)) a b ≤ jumpCount f (-b) (-a) := by
  rw [(reflected_left_step hm h).jumpCount_eq, h.jumpCount_eq]
  refine Set.ncard_le_ncard_of_injOn (fun t => -t) ?_ (fun _ _ _ _ he => neg_injective he)
    (h.jumps _ _)
  rintro t ⟨ht,hn⟩
  exact ⟨⟨neg_le_neg ht.2,neg_le_neg ht.1⟩,
    fun hc => hn ((continuousAt_left_of_mono hm hc).comp continuousAt_id.neg)⟩

theorem direction_ncard (f : ℝ → ℝ) (a b : InteriorDirection) :
    {v ∈ Icc a b | ¬ContinuousAt (fun w => f (increasingSlope w)) v}.ncard =
      (jumpPoints f (increasingSlope a) (increasingSlope b)).ncard := by
  have hm := increasingSlope_strictMono
  refine Set.ncard_congr (fun v _ => increasingSlope v) ?_
    (fun _ _ _ _ h => hm.injective h) ?_
  · rintro v ⟨hv,hn⟩
    exact ⟨⟨hm.monotone hv.1,hm.monotone hv.2⟩,fun h => hn ((signed_continuousAt_iff f v).mpr h)⟩
  · rintro r ⟨hr,hn⟩
    refine ⟨signedDirection r,⟨?_,?_⟩,slope_signedDirection r⟩
    · rw [mem_Icc,←hm.le_iff_le,←hm.le_iff_le,slope_signedDirection]
      exact hr
    · rw [signed_continuousAt_iff,slope_signedDirection]
      exact hn

private theorem rpow_two_sum_bound (x y z q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hq : 0 ≤ q) (h : z ≤ x+y) :
    z^q ≤ 2^q * (x^q + y^q) := by
  have hm : 0 ≤ max x y := hx.trans (le_max_left _ _)
  have hle : z ≤ 2 * max x y := by
    linarith only [h,le_max_left x y,le_max_right x y]
  refine (Real.rpow_le_rpow hz hle hq).trans ?_
  rw [Real.mul_rpow (by norm_num) hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with hxy|hxy
  · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hxy]; exact le_add_of_nonneg_right (by positivity)

/-- A measurable step process with a finite q-th moment of the number
of actual discontinuities in the closed interval [a,b]. -/
structure CountMoment (a b q : ℝ) (U : Environment → ℝ → ℝ) : Prop where
  meas : ∀ r, Measurable fun ω => U ω r
  step : ∀ᵐ ω ∂iid uniformWeights, LocalJumpStep (U ω)
  integrable : Integrable (fun ω => (jumpCount (U ω) a b : ℝ)^q) (iid uniformWeights)

namespace CountMoment
variable {a b q : ℝ} {U V : Environment → ℝ → ℝ}

theorem actual (h : CountMoment a b q U) :
    Integrable (fun ω => ((jumpPoints (U ω) a b).ncard : ℝ)^q) (iid uniformWeights) := by
  refine h.integrable.congr ?_
  filter_upwards [h.step] with ω hs
  rw [hs.jumpCount_eq]

theorem const (a b q : ℝ) (X : Environment → ℝ) (hm : Measurable X) :
    CountMoment a b q (fun ω _ => X ω) := by
  refine ⟨fun _ => hm,ae_of_all _ fun ω => LocalJumpStep.const _,?_⟩
  refine (integrable_const ((0:ℝ)^q)).congr ?_
  refine ae_of_all _ fun ω => ?_
  change (0:ℝ)^q = (jumpCount (fun _ => X ω) a b:ℝ)^q
  rw [(LocalJumpStep.const (X ω)).jumpCount_eq]
  simp [jumpPoints, continuousAt_const]

theorem map₂ (hU : CountMoment a b q U) (hV : CountMoment a b q V)
    (hq : 0 ≤ q) (φ : ℝ → ℝ → ℝ) (hφ : Measurable fun p : ℝ × ℝ => φ p.1 p.2) :
    CountMoment a b q (fun ω r => φ (U ω r) (V ω r)) := by
  let W := fun ω r => φ (U ω r) (V ω r)
  have hw (r : ℝ) : Measurable fun ω => W ω r :=
    hφ.comp ((hU.meas r).prodMk (hV.meas r))
  refine ⟨hw,(hU.step.and hV.step).mono (fun _ h => h.1.map₂ h.2 φ),?_⟩
  have hm := (measurable_of_countable (fun i : ℕ => (i:ℝ)^q)).comp
    (measurable_jumpCount W hw a b)
  refine Integrable.mono' ((hU.integrable.add hV.integrable).const_mul (2^q))
    hm.aestronglyMeasurable ?_
  filter_upwards [hU.step,hV.step] with ω hu hv
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact rpow_two_sum_bound _ _ _ _ (by positivity) (by positivity) (by positivity) hq
    (by exact_mod_cast count_map₂_le hu hv φ a b)

theorem reflected (hU : CountMoment (-b) (-a) q U) (hm : ∀ ω, Monotone (U ω))
    (hq : 0 ≤ q) : CountMoment a b q (fun ω r => Function.leftLim (U ω) (-r)) := by
  let V := fun ω r => Function.leftLim (U ω) (-r)
  have hv (r : ℝ) : Measurable fun ω => V ω r :=
    (measurable_mono_leftLim U hU.meas hm).comp (measurable_id.prodMk measurable_const)
  refine ⟨hv,hU.step.mono (fun ω h => reflected_left_step (hm ω) h),?_⟩
  have hmV := (measurable_of_countable (fun i : ℕ => (i:ℝ)^q)).comp
    (measurable_jumpCount V hv a b)
  refine Integrable.mono' hU.integrable hmV.aestronglyMeasurable ?_
  filter_upwards [hU.step] with ω hs
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast count_reflected_le (hm ω) hs a b) hq

end CountMoment

#print axioms count_map₂_le
#print axioms count_reflected_le
#print axioms direction_ncard
#print axioms CountMoment.map₂
#print axioms CountMoment.reflected
end KpzJumpAudit.FiniteLPP
