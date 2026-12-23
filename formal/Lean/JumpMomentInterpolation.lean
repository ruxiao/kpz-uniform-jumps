import JumpUniformPositive
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Classical MeasureTheory Set Real
namespace KpzJumpAudit

theorem abs_moment_pointwise (y t : ℝ) (ht : 0<t) :
    y^2 ≤ t*|y|+y^4/t^2 := by
  have h2 : |y|^2=y^2 := sq_abs y
  have h4 : |y|^4=y^4 := by rw [show 4=2*2 by norm_num,pow_mul,h2,←pow_mul]
  rw [← h2, ← h4]
  rcases le_total |y| t with h|h
  · exact le_add_of_le_of_nonneg (by nlinarith only [mul_le_mul_of_nonneg_right h (abs_nonneg y)]) (by positivity)
  · have he : |y|^2 ≤ |y|^4/t^2 := by
      rw [le_div_iff₀ (by positivity : 0<t^2)]
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h 2) (sq_nonneg |y|)]
    exact le_add_of_nonneg_of_le (by positivity) he

theorem moment_interpolation_positive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c C : ℝ) (hc : 0<c) (hC : 0<C) :
    ∃ a : ℝ, 0<a ∧ ∀ (l : ℝ) (X : Ω → ℝ), 0<l →
      Integrable X P → Integrable (fun ω => X ω ^2) P →
      Integrable (fun ω => X ω ^4) P →
      (∫ ω,X ω ∂P)=0 →
      c*l ≤ (∫ ω,X ω ^2 ∂P) →
      (∫ ω,X ω ^4 ∂P) ≤ C*l^2 →
      a*Real.sqrt l ≤ ∫ ω,max 0 (X ω) ∂P := by
  let R := Real.sqrt (2*C/c)
  have hR : 0<R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R^2=2*C/c := Real.sq_sqrt (by positivity)
  refine ⟨c/(4*R),by positivity,?_⟩
  intro l X hl hX h2 h4 hm low high
  let t := R*Real.sqrt l
  have ht : 0<t := mul_pos hR (Real.sqrt_pos.2 hl)
  have ht2 : t^2=2*C*l/c := by
    dsimp [t]
    rw [mul_pow,hR2,Real.sq_sqrt hl.le]
    ring
  have h := integral_mono h2 ((hX.abs.const_mul t).add (h4.div_const (t^2))) (fun ω => abs_moment_pointwise (X ω) t ht)
  change (∫ ω,X ω^2 ∂P) ≤ ∫ ω,t*|X ω|+X ω^4/t^2 ∂P at h
  rw [integral_add (hX.abs.const_mul t) (h4.div_const (t^2)),integral_const_mul,integral_div] at h
  have hhigh : (∫ ω,X ω^4 ∂P)/t^2 ≤ c*l/2 := by
    rw [div_le_iff₀ (by positivity : 0<t^2),ht2]
    exact high.trans_eq (by field_simp)
  have habs : c*l/2 ≤ t*(∫ ω,|X ω| ∂P) := by linarith
  have hrel : (∫ ω,max 0 (X ω) ∂P) = (∫ ω,|X ω| ∂P)/2 := by
    have he : (fun ω => max 0 (X ω))=fun ω => (|X ω|+X ω)/2 := by
      funext ω
      by_cases h : 0≤X ω
      · rw [max_eq_right h,abs_of_nonneg h]; ring
      · rw [max_eq_left (le_of_not_ge h),abs_of_neg (lt_of_not_ge h)]; ring
    rw [he,integral_div,integral_add hX.abs hX,hm,add_zero]
  rw [hrel]
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have H : c*Real.sqrt l/2 ≤ R*(∫ ω,|X ω| ∂P) := by
    apply (mul_le_mul_iff_right₀ hs).mp
    convert habs using 1
    · calc
        Real.sqrt l*(c*Real.sqrt l/2) = c*(Real.sqrt l)^2/2 := by ring
        _ = c*l/2 := by rw [Real.sq_sqrt hl.le]
    · dsimp [t]; ring
  have hfinal : c*Real.sqrt l/2/R ≤ ∫ ω,|X ω| ∂P := (div_le_iff₀ hR).2 (by simpa only [mul_comm R] using H)
  have hh := div_le_div_of_nonneg_right hfinal (by norm_num : (0:ℝ) ≤ 2)
  convert hh using 1 <;> field_simp <;> ring

#print axioms moment_interpolation_positive
end KpzJumpAudit
