module

public import LPP.Layer.Score
public import LPP.Tube.Deviation
public import LPP.Directional.BracketContacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The row residual in a moving layer frame, p. 88 -/

@[expose] public section
noncomputable section
open Set

namespace LPP.Layer
open Tube Directional

variable {a b : Site} {ρ W : ℝ}

@[simp] theorem layer_neg (a : Site) : layer (-a) = -layer a := by
  simp only [layer,Prod.fst_neg,Prod.snd_neg]
  ring

theorem x_neg (v c W : ℝ) (a : Site) : x v (-c) W (-a) = -x v c W a := by
  rw [x,x,layer_neg,Prod.fst_neg,Int.cast_neg,Int.cast_neg]
  ring

theorem diam_le_turn (v W : ℝ) (π : Path a b) : diam v W π ≤ diam v W (turn π) := by
  apply diam_le v 0 W π
  intro u hu w hw
  have h := abs_sub_le_diam v (-0) W (turn π) (turn_visits hu) (turn_visits hw)
  rw [x_neg,x_neg,neg_sub_neg,abs_sub_comm] at h
  exact h

/-- The shift c is in station units. Passing to the row residual
multiplies the entire quantity W x + c by 1 + ρ. -/
theorem position_eq (hρ : 0 ≤ ρ) (hW : 0 < W) (c : ℝ) (a : Site) :
    position ρ a = (1+ρ)*(W*x (fraction ρ) c W a + c) := by
  have h : 0 < ρ+1 := by positivity
  rw [x,mul_div_cancel₀ _ hW.ne',sub_add_cancel,position,fraction,layer,Int.cast_add]
  field_simp
  ring

theorem start_position (hρ : 0 ≤ ρ) (hW : 0 < W) {c : ℝ}
    (hx : |x (fraction ρ) c W a| ≤ 1) :
    |position ρ a - (1+ρ)*c| ≤ (1+ρ)*W := by
  rw [position_eq hρ hW c, ← mul_sub,add_sub_cancel_right,← mul_assoc,abs_mul,
    abs_of_pos (by positivity : 0 < (1+ρ)*W)]
  exact mul_le_of_le_one_right (by positivity) hx

theorem start_row {v c : ℝ} {s T : ℤ} (hv : v ∈ Icc (0:ℝ) 1) (hW : 0 < W)
    (hs : s ≤ layer a) (ht : layer a ≤ s+T) (hx : |x v c W a| ≤ 1) :
    |(a.2:ℝ) - ((1-v)*s-c)| ≤ (T:ℝ)+W := by
  have hs' : (s:ℝ) ≤ layer a := Int.cast_le.mpr hs
  have ht' : (layer a:ℝ) ≤ s+T := by exact_mod_cast ht
  have h₁ : 0 ≤ (1-v)*((layer a:ℝ)-s) :=
    mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hs')
  have h₂ : (1-v)*((layer a:ℝ)-s) ≤ (T:ℝ) :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hs') (sub_le_self 1 hv.1)).trans
      (by linarith only [ht'])
  have he : (a.2:ℝ) - ((1-v)*s-c) = (1-v)*((layer a:ℝ)-s) - W*x v c W a := by
    rw [x,mul_div_cancel₀ _ hW.ne',layer,Int.cast_add]
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rwa [abs_of_nonneg h₁]
  · rw [abs_mul,abs_of_pos hW]
    exact mul_le_of_le_one_right hW.le hx

/-- A single visited vertex witnesses at least half the normalized diameter
relative to any prescribed row residual. -/
theorem diam_witness (hρ : 0 ≤ ρ) (hW : 0 < W) (γ : ℝ) (π : Path a b) :
    ∃ u, π.Visits u ∧ diam (fraction ρ) W π * W ≤ 2 * |position ρ u - γ| := by
  obtain ⟨u,hu,w,hw,he⟩ := diam_attained (fraction ρ) 0 W π
  have hb : diam (fraction ρ) W π * W ≤ |position ρ u - position ρ w| := by
    rw [show position ρ u - position ρ w =
      (1+ρ) * ((x (fraction ρ) 0 W u - x (fraction ρ) 0 W w) * W) by
        rw [position_eq hρ hW 0,position_eq hρ hW 0]; ring,
      abs_mul, abs_mul, abs_of_pos hW, abs_of_pos (by positivity : 0 < 1+ρ), he]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hρ)
  have h := hb.trans (abs_sub_le _ γ _)
  rw [abs_sub_comm γ] at h
  rcases le_total |position ρ u - γ| |position ρ w - γ| with h' | h'
  · exact ⟨w,hw,by linarith only [h,h']⟩
  · exact ⟨u,hu,by linarith only [h,h']⟩

end LPP.Layer
