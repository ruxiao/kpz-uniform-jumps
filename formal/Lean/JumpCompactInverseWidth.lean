import JumpShapeWidth

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP
theorem deficitWidth_inverse_time_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d B : ℝ) (hB : 1≤B) (hends : ∀ v∈({0,1}:Set ℝ),shapeDeficit μ d v≤B) :
    ∀ T A : ℝ,1≤T → 1≤A →
      1/(2*B)≤T*deficitWidth μ d (A/T) := by
  intro T A hT hA
  have hT' : 0<T := by linarith
  have hB' : 0<B := by linarith
  obtain ⟨u,hu,hu0⟩ := deficit_contact μ hμ d
  let v : ℝ := if u≤1/2 then 1 else 0
  have hv : v∈Icc (0:ℝ) 1 := by unfold v;split <;> norm_num
  have hvsep : 1/2≤|v-u| := by
    unfold v
    split
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith [hu.1])]
      linarith
  have hvB : shapeDeficit μ d v≤B := by
    apply hends
    unfold v
    split <;> simp
  let a := 1/(T*B)
  have ha : 0≤a := by unfold a;positivity
  have ha1 : a≤1 := (div_le_iff₀ (by positivity : 0<T*B)).mpr (by nlinarith only [mul_le_mul hT hB (by norm_num : 0≤(1:ℝ)) (by linarith : 0≤T)])
  let z := a*v+(1-a)*u
  have hz := deficit_convex μ hμ d v u a (1-a) hv hu ha (by linarith) (by ring)
  have he : a*B=1/T := by unfold a;field_simp
  have hzu : z∈deficitSet μ d (A/T) := ⟨hz.1,by
    have h := mul_le_mul_of_nonneg_left hvB ha
    have h' := div_le_div_of_nonneg_right hA hT'.le
    change shapeDeficit μ d (a*v+(1-a)*u)≤A/T
    have h0 := hz.2
    rw [hu0,mul_zero,add_zero] at h0
    exact h0.trans (h.trans (he.le.trans h'))⟩
  have huu : u∈deficitSet μ d (A/T) := ⟨hu,by rw [hu0];positivity⟩
  have h := distance_le_deficitWidth μ d (A/T) z u hzu huu
  have he' : z-u=a*(v-u) := by unfold z;ring
  rw [he',abs_mul,abs_of_nonneg ha] at h
  have hh := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hvsep ha).trans h) hT'.le
  have he'' : T*(a*(1/2))=1/(2*B) := by unfold a;field_simp <;> ring
  rwa [he''] at hh


#print axioms deficitWidth_inverse_time_bounded
end KpzJumpAudit.FiniteLPP
