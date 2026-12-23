import JumpMomentInterpolation

noncomputable section
open MeasureTheory Set Real
namespace KpzJumpAudit

theorem two_attachment_lower (x a b : ℝ) :
    max 0 x - max 0 (-a) - max 0 (-b) ≤ max a (x+b) := by
  by_cases hx : 0≤x
  · rw [max_eq_right hx]
    have hb : -max 0 (-b) ≤ b := by linarith [le_max_right 0 (-b)]
    have ha := le_max_left (0:ℝ) (-a)
    have h := le_max_right a (x+b)
    linarith
  · rw [max_eq_left (le_of_not_ge hx)]
    have ha : -max 0 (-a)≤a := by linarith [le_max_right 0 (-a)]
    have hb := le_max_left (0:ℝ) (-b)
    have h := le_max_left a (x+b)
    linarith

theorem integrable_positive_part {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) : Integrable (fun ω=>max 0 (X ω)) P := by
  convert (hX.abs.add hX).div_const 2 using 1
  funext ω
  change max 0 (X ω)=(|X ω|+X ω)/2
  by_cases h : 0≤X ω
  · rw [max_eq_right h,abs_of_nonneg h]; ring
  · rw [max_eq_left (le_of_not_ge h),abs_of_neg (lt_of_not_ge h)]; ring

theorem stationary_two_attachments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X A B M : Ω → ℝ}
    (hX : Integrable X P) (hA : Integrable A P) (hB : Integrable B P) (hM : Integrable M P)
    (hh : ∀ᵐ ω ∂P, max (A ω) (X ω+B ω)≤M ω)
    (hm : (∫ ω,M ω ∂P)=0) :
    (∫ ω,max 0 (X ω) ∂P) ≤ (∫ ω,max 0 (-A ω) ∂P)+(∫ ω,max 0 (-B ω) ∂P) := by
  have hXp := integrable_positive_part hX
  have hAn := integrable_positive_part hA.neg
  have hBn := integrable_positive_part hB.neg
  change Integrable (fun ω=>max 0 (-A ω)) P at hAn
  change Integrable (fun ω=>max 0 (-B ω)) P at hBn
  have h := integral_mono_ae ((hXp.sub hAn).sub hBn) hM
    (hh.mono fun ω hω => (two_attachment_lower (X ω) (A ω) (B ω)).trans hω)
  change (∫ ω,max 0 (X ω)-max 0 (-A ω)-max 0 (-B ω) ∂P) ≤ ∫ ω,M ω ∂P at h
  have h1 := integral_sub (hXp.sub hAn) hBn
  simp only [Pi.sub_apply] at h1
  have h2 := integral_sub hXp hAn
  rw [h1,h2,hm] at h
  linarith

theorem width_from_stationary_test (a K amin : ℝ) (ha : 0<a) (hK : 0≤K) (hmin : 0<amin) :
    ∃ C : ℝ, 0<C ∧ ∀ W : ℕ, ∀ A : ℝ, amin≤A →
      (3≤W → a*Real.sqrt ((W:ℝ)-1)≤2*K*A) → (W:ℝ)≤C*A^2 := by
  refine ⟨(2*K/a)^2+3/amin^2,by positivity,?_⟩
  intro W A hA H
  have hAp : 0<A := hmin.trans_le hA
  have hm : 1≤A^2/amin^2 := (le_div_iff₀ (by positivity)).2 (by simpa using pow_le_pow_left₀ hmin.le hA 2)
  have hsmall : 3≤(3/amin^2)*A^2 := by
    have he : (3:ℝ) ≤ 3*(A^2/amin^2) := by linarith
    convert he using 1 <;> ring
  by_cases hW : 3≤W
  · have h := H hW
    have hw : 0≤(W:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show (1:ℕ)≤W by omega))
    have h' : Real.sqrt ((W:ℝ)-1)≤ (2*K/a)*A := by
      have he := (le_div_iff₀ ha).2 (by simpa only [mul_comm a] using h)
      convert he using 1 <;> ring
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    rw [Real.sq_sqrt hw,mul_pow] at hs
    nlinarith only [hs,hsmall]
  · have hW' : (W:ℝ)≤3 := by exact_mod_cast (show W≤3 by omega)
    have hn : 0≤(2*K/a)^2*A^2 := by positivity
    nlinarith only [hW',hsmall,hn]

#print axioms stationary_two_attachments
#print axioms width_from_stationary_test
end KpzJumpAudit
