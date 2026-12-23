import JumpContactRadius
import JumpUniformInterceptDerivative

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- The actual Uniform contact has a two-sided interval of radius
a W_T/T inside the s_T-sublevel, uniformly on compact slopes.
This is the first geometric input of (18.2). -/
theorem uniform_contact_radius_compact (a e : ℝ) (hae : a≤e) (r : ℕ)
    (C₃ : ℝ) (hC₃ : 0<C₃)
    (Hwidth : ∀ d∈Icc a e,∀ T : ℕ,0<T→
      let b := intercept (simplex LPP.uniformWeights) d
      let A := timeScale T (LPP.uniformWeights:Measure ℝᵒᵈ) b d
      (timeWidth T (LPP.uniformWeights:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)≤C₃*A^2) :
    ∃ T₀ : ℕ,∃ c C : ℝ,0<c ∧ 0<C ∧
      ∀ d∈Icc a e,∀ T : ℕ,T₀≤T→
        let μ := LPP.uniformWeights
        let b := intercept (simplex μ) d
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
        let v := uniformContact d
        ∀ x, |x-v|≤2*c*W/T→
          x∈Ioo (0:ℝ) 1 ∧ shapeDeficit μ d x≤A/T ∧ |deriv (simplex μ) x-d|≤C/A := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨T₁,C,hC,HD⟩ := uniform_slope_sensitivity_compact a e hae
  let c := 1/(4*C*C₃)
  have hc : 0<c := by unfold c;positivity
  refine ⟨T₁+1,c,C,hc,hC,?_⟩
  intro d hd T hT
  dsimp only
  let b := intercept (simplex μ) d
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
  let s := A/(T:ℝ)
  let v := uniformContact d
  have hTpos : 0<T := by omega
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hA : 0<A := zero_lt_one.trans_le (timeScale_ge_one T _ b d)
  have hs : 0<s := by unfold s;positivity
  have H' := HD d hd T (by omega)
  have h0 : s<shapeDeficit μ d 0 := by
    by_contra! H
    have H₀ := H' 0 ⟨le_rfl,zero_le_one⟩ (H.trans (by linarith))
    exact (lt_irrefl 0) H₀.1.1
  have h1 : s<shapeDeficit μ d 1 := by
    by_contra! H
    have H₁ := H' 1 ⟨zero_le_one,le_rfl⟩ (H.trans (by linarith))
    exact (lt_irrefl 1) H₁.1.2
  have hrad := contact_radius_in_sublevel μ hμ d s (C/A) v hs (by positivity)
    (uniformContact_spec d).1 (uniformContact_spec d).2 h0 h1
    (fun x hx _=>(H' x hx.1 (hx.2.trans (by linarith))).2)
  have hbound : 2*c*W/T≤s/(C/A) := by
    have hW := Hwidth d hd T hTpos
    change W≤C₃*A^2 at hW
    have hh := mul_le_mul_of_nonneg_left hW (by positivity : 0≤2*c/T)
    have hEq : 2*c/T*(C₃*A^2)=s/(C/A)/2 := by unfold c s;field_simp <;> ring
    rw [hEq] at hh
    have hpos : 0≤s/(C/A) := by positivity
    calc
      2*c*W/T=2*c/T*W := by ring
      _≤s/(C/A)/2 := hh
      _≤s/(C/A) := by linarith
  intro x hx
  have hxb := abs_le.mp (hx.trans hbound)
  have hxS := hrad (show x∈Icc (v-s/(C/A)) (v+s/(C/A)) from ⟨by linarith [hxb.1],by linarith [hxb.2]⟩)
  have hh := H' x hxS.1 (hxS.2.trans (by linarith))
  exact ⟨hh.1,hxS.2,hh.2⟩

#print axioms uniform_contact_radius_compact
end KpzJumpAudit.FiniteLPP
