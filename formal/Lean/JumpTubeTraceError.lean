import JumpTubeScales
import JumpVisitLinearTail

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def traceError {B d : ℝ} (f : UniformTilt B d) (t x : ℤ) (k : ℕ)
    (ω : Environment) : ℝ :=
  |(backTrace (fun q => f.profile q ω) k t x:ℝ) - (x:ℝ) + uniformContact d * k|

theorem uniform_trace_error (a b Bm : ℝ) (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ C D γ : ℝ, 0 < C ∧ 0 < D ∧ 0 < γ ∧
    ∀ d ∈ Icc a b, ∀ f : UniformTilt Bm d, ∀ (t x : ℤ) (k : ℕ), 0 < k →
    ∀ z : ℝ, 1 ≤ z →
    (LPP.iid LPP.uniformWeights).real {ω | D * z * tubeW d k < traceError f t x k ω} ≤
      C * exp (-γ * √z) := by
  obtain ⟨r,hr,hs,_,_,C₃,_,_,_,_,h₃,_,_,H,_⟩ := uniform_all_scales_loss_strip_compact a b hab
  obtain ⟨γ,C,R,S,hγ,hC,hR,_,h⟩ := uniform_visit_linear_tail a b hab r hr hs C₃ Bm h₃ hBm
    (fun d hd n hn => (H d hd n hn).2.2.1)
  refine ⟨C,2*R*C₃,γ,hC,by positivity,hγ,?_⟩
  intro d hd f t x k hk z hz
  have hz₀ : 0 < z := by linarith
  let L := (x:ℝ)-uniformContact d*t
  let l := ⌈z⌉₊
  have hl : 0 < l := Nat.ceil_pos.mpr hz₀
  have hl' : (l:ℝ) ≤ 2*z := by linarith [show (l:ℝ)<z+1 from Nat.ceil_lt_add_one hz₀.le]
  have HA := tubeA_pos d k
  have HR := visitorSlopeRadius_pos r hr
  have H₀ := h d hd f k hk (fun _ : Unit => d) (fun _ => f)
    (by intro j; simp only [sub_self,abs_zero]; exact div_nonneg (mul_nonneg HR.le HA.le) (Nat.cast_nonneg _)) t L l hl
  refine (measureReal_mono ?_).trans (H₀.trans ?_)
  · intro ω hω
    refine ⟨(),x,⟨0,by omega,?_⟩,?_⟩
    · simp [backTrace,L]
    · intro hbad
      have hdia := hbad.1 0 k (by omega) le_rfl
      simp only [Nat.sub_zero,Nat.sub_self,backTrace,Nat.cast_zero,mul_zero,sub_zero] at hdia
      change 2*R*C₃*z*tubeW d k < traceError f t x k ω at hω
      apply hω.not_ge
      unfold traceError
      rw [show ∀ a b c : ℝ, a-b+c=a-(b-c) by intros; ring]
      refine hdia.trans ?_
      have hw := tubeW_pos d k
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hl' hR.le) (H d hd k hk).2.2.1
        (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      unfold tubeW tubeA
      ring
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (Nat.le_ceil z)) (by linarith))) hC.le

#print axioms uniform_trace_error
end KpzJumpAudit.FiniteLPP
