import JumpCompactShapeCompare
import JumpUniformInterceptDerivative

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- The finite preferred displacement differs from the actual shape
contact line by O(W_T), uniformly on compact slopes and at all times.
This converts the moving coordinates used by the audited strips to
the true characteristic coordinates used in Proposition 2.1. -/
theorem uniform_preferred_contact_drift (a e : ℝ) (r : ℕ) (hr:10≤r)
    (HS : ∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r) :
    ∃ D : ℝ,0<D ∧ ∀ d∈Icc a e,∀ T : ℕ,0<T →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      |(T:ℝ)*uniformContact d-preferredPos T (μ:Measure ℝᵒᵈ) b d|≤D*W := by
  let μ := LPP.uniformWeights
  obtain ⟨θ,δ,C,hθ,hδ,hC,H⟩ := conditionB_shape_comparison_first_uniform μ LPP.uniform_conditionB (Icc a e) r hr HS
  refine ⟨(Real.log C+1)/δ,by positivity [Real.log_nonneg hC],?_⟩
  intro d hd T hT
  have HH := H d hd T hT (uniformContact d) (uniformContact_spec d).1
  let b := intercept (simplex μ) d
  let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  have hψ := (uniformContact_spec d).2
  change b+d*uniformContact d-simplex μ (uniformContact d)=0 at hψ
  change |(T:ℝ)*uniformContact d-preferredPos T (μ:Measure ℝᵒᵈ) b d|≤
    W/δ*(Real.log C+θ*T*(b+d*uniformContact d-simplex μ (uniformContact d))/A) at HH
  rw [hψ,mul_zero,zero_div,add_zero] at HH
  have hW : 0≤W := by unfold W;positivity
  exact HH.trans (by
    calc
      W/δ*Real.log C=(Real.log C/δ)*W := by ring
      _≤((Real.log C+1)/δ)*W := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hδ.le) hW)

/-- Changing a moving slope by O(W/T) changes every pairwise
displacement within the duration T by O(W), with no path assumption. -/
theorem diameter_change_of_velocity (x : ℕ→ℝ) (T t u : ℕ) (ht:t≤T) (hu:u≤T)
    (v v' D W R : ℝ) (hD:0≤D) (hW:0≤W)
    (hvel : |v-v'| *(T:ℝ)≤D*W)
    (hdiam : |(x t-v*t)-(x u-v*u)|≤R*W) :
    |(x t-v'*t)-(x u-v'*u)|≤(R+D)*W := by
  have htime : |(t:ℝ)-u|≤T := by
    rw [abs_le]
    constructor <;> linarith [show (t:ℝ)≤T by exact_mod_cast ht,show (u:ℝ)≤T by exact_mod_cast hu,
      Nat.cast_nonneg (α:=ℝ) t,Nat.cast_nonneg (α:=ℝ) u]
  have hh := abs_add_le ((x t-v*t)-(x u-v*u)) ((v-v')*((t:ℝ)-u))
  rw [show (x t-v*t)-(x u-v*u)+(v-v')*((t:ℝ)-u)=(x t-v'*t)-(x u-v'*u) by ring,abs_mul] at hh
  have hprod := (mul_le_mul_of_nonneg_left htime (abs_nonneg (v-v'))).trans hvel
  linarith only [hh,hdiam,hprod]

#print axioms uniform_preferred_contact_drift
#print axioms diameter_change_of_velocity
end KpzJumpAudit.FiniteLPP
