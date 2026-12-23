import JumpWidthComparison
import JumpCompactShapeCompare
import JumpCompactInverseWidth

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem conditionB_shape_width_comparison_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (S : Set ℝ) (r : ℕ) (hr : 10≤r)
    (hshared : ∀ d∈S,SharedStripBound μ d r) (B : ℝ) (hB : 1≤B)
    (hends : ∀ d∈S,∀ v∈({0,1}:Set ℝ),shapeDeficit μ d v≤B) :
    ∃ L U : ℝ,0<L ∧ 0<U ∧ ∀ d∈S,
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,0<T →
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
        L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T) := by
  obtain ⟨θ,δ,C,hθ,hδ,hC,hfirst⟩ := conditionB_shape_comparison_first_uniform μ hμ S r hr hshared
  let K := (r:ℝ)^4
  let L := δ/(2*(Real.log C+θ))
  let U := K+2*B
  have hlog := Real.log_nonneg hC
  have hL : 0<L := by unfold L;positivity
  have hU : 0<U := by unfold U K;positivity
  refine ⟨L,U,hL,hU,?_⟩
  intro d hdS
  specialize hfirst d hdS
  have hinv := deficitWidth_inverse_time_bounded μ hμ d B hB (hends d hdS)
  dsimp only
  intro T hT
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
  let c := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)
  have hA : 1≤A := timeScale_ge_one T _ b d
  have hAr : 0<A := by linarith
  have hT1 : (1:ℝ)≤T := by exact_mod_cast (show 1≤T by omega)
  have hTr : (0:ℝ)<T := by linarith
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hW : 0≤W := by unfold W;positivity
  have H (x : ℝ) (hx : x∈deficitSet μ d (A/T)) :
      |T*x-c|≤W/δ*(Real.log C+θ) := by
    have h := hfirst T hT x hx.1
    change |T*x-c|≤W/δ*(Real.log C+θ*T*shapeDeficit μ d x/A) at h
    have h1 : (T:ℝ)*shapeDeficit μ d x≤A := by
      have H := (le_div_iff₀ hTr).mp hx.2
      nlinarith only [H]
    have h2 := (div_le_iff₀ hAr).mpr (show θ*T*shapeDeficit μ d x≤θ*A by
      nlinarith only [mul_le_mul_of_nonneg_left h1 hθ.le])
    exact h.trans (mul_le_mul_of_nonneg_left (show Real.log C+θ*T*shapeDeficit μ d x/A≤Real.log C+θ by linarith only [h2]) (by positivity))
  have hupper : deficitWidth μ d (A/T)≤(2*(W/δ*(Real.log C+θ)))/(T:ℝ) := by
    apply deficitWidth_le μ hμ d (A/T) _ (by positivity)
    intro x hx y hy
    have hx' := H x hx
    have hy' := H y hy
    have hh := abs_add_le (T*x-c) (-(T*y-c))
    rw [abs_neg,show T*x-c+ -(T*y-c)=(T:ℝ)*(x-y) by ring,abs_mul,abs_of_pos hTr] at hh
    exact (le_div_iff₀ hTr).mpr (by nlinarith only [hh,hx',hy'])
  have hmul := mul_le_mul_of_nonneg_left hupper (show 0≤L*(T:ℝ) by positivity)
  have he : L*(T:ℝ)*(2*(W/δ*(Real.log C+θ))/(T:ℝ))=W := by
    have h1 : Real.log C+θ≠0 := by linarith
    unfold L
    field_simp
  rw [he] at hmul
  have hWb := bandWidth_upper_sublevel μ hμ d K hK T hT
  change W≤K*T*deficitWidth μ d (A/T)+1 at hWb
  have hB' : 0<2*B := by positivity
  have hI := hinv T A hT1 hA
  have hI' := (div_le_iff₀ hB').mp hI
  change L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T)
  refine ⟨hmul,?_⟩
  unfold U
  nlinarith only [hI',hWb]

#print axioms conditionB_shape_width_comparison_uniform
end KpzJumpAudit.FiniteLPP
