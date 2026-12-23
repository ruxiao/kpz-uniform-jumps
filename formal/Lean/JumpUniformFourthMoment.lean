import JumpUniformDirectionalL2
import JumpFourthOfELp
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
open scoped ENNReal
namespace KpzJumpAudit

/-- Actual centered diagonal increments have fourth moments bounded uniformly
over a compact interval of labels. -/
theorem uniform_diagonal_fourth_compact {p₀ p₁ : ℝ}
    (hp₀ : (∫ t,t ∂uniformWeights)<p₀) (hp₁ : p₀≤p₁) :
    ∃ C : ℝ, 0<C ∧ ∀ v ∈ Ioo (0:ℝ) 1,
      let p := label uniformWeights (deriv (simplex uniformWeights) v)
      let q := price uniformWeights p
      p∈Icc p₀ p₁ →
      ∀ (B : BusemannField), Measurable B → BusemannLimit uniformWeights v B →
      ∀ k : ℕ,
        let X := fun ω => B ω 0 (k,-(k:ℤ)) - (p-q)*k
        Integrable (fun ω => X ω^4) (iid uniformWeights) ∧
        (∫ ω,X ω^4 ∂iid uniformWeights)≤C*(k:ℝ)^2 := by
  obtain ⟨K,hK,H⟩ := directional_field uniform_conditionB hp₀ hp₁
  refine ⟨(4*K)^4,by positivity,?_⟩
  intro v hv
  dsimp only
  let d := deriv (simplex uniformWeights) v
  let p := label uniformWeights d
  let q := price uniformWeights p
  change p∈Icc p₀ p₁ → _
  intro hp B hM hB k
  let u : Site := (1,-1)
  let y : Site := (k,-(k:ℤ))
  have hy : (0:Site)+(k:ℤ)•u=y := by ext <;> simp [u,y]
  obtain ⟨ν,B',hν,hh,hi,he,hs,hcl,hrep,hMax⟩ := H p hp
  have hc : v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights p) := by
    change v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights (label uniformWeights d))
    rw [slope_label uniform_conditionB]
    exact deriv_contact uniform_conditionB hv ((simplex_regular uniform_conditionB).1 _ hv)
  have hbe := hB.unique (hrep.limit hc) hv
  let X := fun ω => B ω 0 y - (p-q)*k
  let X' := fun ω => B' ω 0 y - (p-q)*k
  let Y := centered p q 0 y
  have hE : X=ᵐ[iid uniformWeights]X' := hbe.mono fun ω hω => by
    dsimp [X,X']; rw [hω]
  have F : Measurable X' := ((measurable_pi_apply y).comp ((measurable_pi_apply (0:Site)).comp hrep.1)).sub measurable_const
  have hw := hν.weights_preserving rfl
  have hstate : (fun s=>X' (weights s))=ᵐ[(ν : Measure State)]Y := by
    filter_upwards [hrep.2.1] with s Hs
    dsimp [X',Y,centered]
    rw [Hs 0 y]
    simp [y]
    ring
  have hb := hMax 0 u (Or.inr (Or.inr rfl)) 4 (by norm_num) k
  have hf : ENNReal.ofReal (4:ℝ)=(4:ℝ≥0∞) := by norm_num
  rw [hf] at hb
  have hmax : eLpNorm Y (4:ℝ≥0∞) (ν:Measure State) ≤ ENNReal.ofReal (K*4*Real.sqrt k) := by
    refine (eLpNorm_mono_ae (measurable_centered p q 0 y).aestronglyMeasurable ?_).trans hb
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (centeredMax_nonneg p q 0 u k s)]
    have h := le_centeredMax p q 0 u (k:=k) (i:=(k:ℤ)) (by simp) s
    rw [hy] at h
    exact h
  obtain ⟨hY,hY4⟩ := fourth_of_eLp_bound (by positivity) hmax
  have hpowAE : (fun ω=>X ω^4)=ᵐ[iid uniformWeights](fun ω=>X' ω^4) := hE.mono fun _ h => congrArg (fun r : ℝ=>r^4) h
  have hpowstate : (fun s=>X' (weights s)^4)=ᵐ[(ν : Measure State)](fun s=>Y s^4) := hstate.mono fun _ h => congrArg (fun r : ℝ=>r^4) h
  change Integrable (fun ω=>X ω^4) (iid uniformWeights) ∧ (∫ ω,X ω^4 ∂iid uniformWeights)≤(4*K)^4*(k:ℝ)^2
  constructor
  · apply (integrable_congr hpowAE).mpr
    rw [← hw.map_eq]
    apply (integrable_map_measure (F.pow_const 4).aestronglyMeasurable hw.measurable.aemeasurable).mpr
    exact (integrable_congr hpowstate).mpr hY
  · rw [integral_congr_ae hpowAE,← hw.map_eq,integral_map hw.measurable.aemeasurable (F.pow_const 4).aestronglyMeasurable,integral_congr_ae hpowstate]
    exact hY4.trans_eq (by rw [mul_pow,show (Real.sqrt (k:ℝ))^4=(k:ℝ)^2 by rw [show 4=2*2 by norm_num,pow_mul,Real.sq_sqrt (by positivity)]]; ring)

#print axioms uniform_diagonal_fourth_compact
end KpzJumpAudit
