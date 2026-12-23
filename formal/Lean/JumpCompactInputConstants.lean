import JumpShapeWidth
import JumpScaleAdd
import LPP.Directional.CostShape

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- All supporting planes over a compact interval of slopes have
bounded coefficients. No contact uniqueness is needed. -/
theorem compact_slope_plane_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (a e : ℝ) :
    ∃ D B : ℝ,0≤D ∧ 1≤B ∧ ∀ d∈Icc a e,
      |intercept (simplex μ) d|+|d|≤D ∧
      ∀ x∈({0,1}:Set ℝ),shapeDeficit μ d x≤B := by
  let M := |a|+|e|
  let D := |intercept (simplex μ) 0|+2*M
  let B := 1+D+|∫ x,x ∂μ|
  have hD : 0≤D := by unfold D M;positivity
  have hB : 1≤B := by unfold B;linarith only [hD,abs_nonneg (∫ x,x ∂μ)]
  refine ⟨D,B,hD,hB,?_⟩
  intro d hd
  have hm : |d|≤M := by
    apply abs_le.mpr
    constructor <;> unfold M <;> linarith only [hd.1,hd.2,neg_abs_le a,le_abs_self e,abs_nonneg a,abs_nonneg e]
  have HL := (lipschitzWith_intercept hμ).dist_le_mul d 0
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,sub_zero] at HL
  have Hb := abs_add_le (intercept (simplex μ) d-intercept (simplex μ) 0) (intercept (simplex μ) 0)
  rw [sub_add_cancel] at Hb
  have Hd : |intercept (simplex μ) d|+|d|≤D := by unfold D;linarith only [Hb,HL,hm]
  refine ⟨Hd,?_⟩
  intro x hx
  have hx' : x∈Icc (0:ℝ) 1 := by
    rcases Set.mem_insert_iff.mp hx with rfl|h
    · exact ⟨le_rfl,zero_le_one⟩
    · rw [Set.mem_singleton_iff.mp h];exact ⟨zero_le_one,le_rfl⟩
  have hm' := (simplex_bounds hμ hx').1
  have H := mul_le_mul_of_nonneg_right (le_abs_self d) hx'.1
  have H' := mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg d)
  unfold B shapeDeficit
  linarith only [Hd,H,H',hm',le_abs_self (intercept (simplex μ) d),neg_abs_le (∫ t,t ∂μ)]

/-- All labels of a compact slope interval lie in a single compact
label interval strictly above the mean; this permits the upstream
uniform directional moment theorem. -/
theorem compact_slope_label_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (a e : ℝ) (hae : a≤e) :
    (∫ t,t ∂μ)<label μ a ∧ label μ a≤label μ e ∧
      ∀ d∈Icc a e,label μ d∈Icc (label μ a) (label μ e) :=
  ⟨mean_lt_label hμ a,(strictMono_label hμ).monotone hae,
    fun d hd=>⟨(strictMono_label hμ).monotone hd.1,(strictMono_label hμ).monotone hd.2⟩⟩

/-- Uniform deterministic finite-time bound on the exact time scale.
Useful for the first smaller record time; in particular A_1≤2+D. -/
theorem timeScale_bounded_coefficients (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d D : ℝ) (hD : |b|+|d|≤D) (n : ℕ) :
    timeScale n μ b d≤1+n*(1+D) := by
  have hD0 : 0≤D := (add_nonneg (abs_nonneg b) (abs_nonneg d)).trans hD
  unfold timeScale
  apply add_le_add le_rfl
  apply Finset.sup'_le
  intro h hh
  let y : Fin (h.val+1) := 0
  refine (preferredNegMean_le_endpoint h.val μ b d y).trans ?_
  let P := Measure.infinitePi (fun _ : Site h.val=>μ)
  have hi := endpoint_neg_integrable y μ hμ b d
  have hbound : ∀ᵐ ω ∂P,max 0 (-endpointScore y ω b d)≤(n:ℝ)*(1+D) := by
    filter_upwards [bounded_weights_ae h.val μ hμ] with ω hω
    apply max_le (by positivity)
    have H := (neg_le_abs _).trans (endpoint_abs_bound y ω b d hω)
    have hle : (h.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ h.isLt
    exact H.trans (mul_le_mul hle (by linarith only [hD]) (by positivity) (by positivity))
  have H := integral_mono_ae hi (integrable_const ((n:ℝ)*(1+D))) hbound
  simpa [endpointNegMean,P] using H

#print axioms compact_slope_plane_bounds
#print axioms compact_slope_label_bounds
#print axioms timeScale_bounded_coefficients
end KpzJumpAudit.FiniteLPP
