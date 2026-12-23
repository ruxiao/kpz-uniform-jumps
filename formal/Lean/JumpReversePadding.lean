import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
noncomputable section
open Real
namespace KpzJumpAudit.FiniteLPP

theorem station_padding (r W T t h J B N : ℕ) (v : ℝ)
    (hv : 0≤v ∧ v≤1) (hT : t+h≤T)
    (hB : (16*r^2+3)*W+5*T≤B)
    (hJ : B≤J) (hN : J+W+B≤N) :
    let x0 := (J:ℝ)-v*(t+h)
    let x1 := (N:ℝ)-v*T-(x0+W)
    (T:ℝ)≤x0 ∧ 8*(r:ℝ)^2*W+2*W+2*T≤x1 ∧ x1+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W := by
  dsimp only
  have hB' : (16*(r:ℝ)^2+3)*W+5*T≤B := by exact_mod_cast hB
  have hJ' : (B:ℝ)≤J := by exact_mod_cast hJ
  have hN' : (J:ℝ)+W+B≤N := by exact_mod_cast hN
  have hT' : (t:ℝ)+h≤T := by exact_mod_cast hT
  have hprev : v*((t:ℝ)+h)≤T := (mul_le_mul_of_nonneg_right hv.2 (by positivity)).trans (by simpa using hT')
  have hprev0 : 0≤v*((t:ℝ)+h) := mul_nonneg hv.1 (by positivity)
  have hvT : v*T≤T := by simpa using mul_le_mul_of_nonneg_right hv.2 (show (0:ℝ)≤T by positivity)
  have hvT0 : 0≤v*T := mul_nonneg hv.1 (by positivity)
  have hrr : 0≤8*(r:ℝ)^2*W := by positivity
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [hB',hJ',hN',hprev,hprev0,hvT,hvT0,hrr,show (0:ℝ)≤W by positivity,show (0:ℝ)≤T by positivity]

/-- Two nested ceilings are not necessary; the chosen station gap is
at most a fixed multiple of W and exceeds twice the tube radius. -/
theorem station_gap (W : ℕ) (hW : 0<W) (ρ : ℝ) (hρ : 0≤ρ) (j : ℕ) :
    let R := ρ*W
    let L := ⌈2*R⌉₊+1
    let j' := j+L
    2*R < |(j:ℝ)-j'| ∧
    (⌈R+2*W⌉₊:ℝ)≤(ρ+3)*W ∧
    (((j:ℤ)-j').natAbs:ℝ)≤(2*ρ+2)*W := by
  dsimp only
  let R := ρ*(W:ℝ)
  let L := ⌈2*R⌉₊+1
  let j' := j+L
  have hW' : (1:ℝ)≤W := by exact_mod_cast hW
  have hR : 0≤R := by positivity
  have hL : (2*R)≤(⌈2*R⌉₊:ℝ) := Nat.le_ceil _
  have hLhi : (⌈2*R⌉₊:ℝ)<2*R+1 := Nat.ceil_lt_add_one (by positivity)
  have hce : (⌈R+2*W⌉₊:ℝ)<R+2*W+1 := Nat.ceil_lt_add_one (by positivity)
  have hdiff : (j:ℝ)-(j':ℝ)=-(L:ℝ) := by unfold j';push_cast;ring
  have hdiffi : (j:ℤ)-(j':ℤ)=-(L:ℤ) := by unfold j';push_cast;ring
  change 2*R < |(j:ℝ)-j'| ∧ _ ∧ _
  rw [hdiff,abs_neg,abs_of_nonneg (by positivity),hdiffi,Int.natAbs_neg,Int.natAbs_natCast]
  have HL : (L:ℝ)=(⌈2*R⌉₊:ℝ)+1 := by unfold L;push_cast;rfl
  rw [HL]
  refine ⟨by linarith,?_,?_⟩
  · unfold R at hce
    nlinarith only [hce,hW']
  · unfold R at hLhi
    nlinarith only [hLhi,hW']

#print axioms station_padding
#print axioms station_gap
end KpzJumpAudit.FiniteLPP
