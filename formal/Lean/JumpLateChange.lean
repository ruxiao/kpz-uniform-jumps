import JumpReceivedBirth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem birth_power_step (x : ℝ) (hx : 0 < x) :
    (x+1)^(-(5:ℝ)/4) ≤ 4*(x^(-(1:ℝ)/4) - (x+1)^(-(1:ℝ)/4)) := by
  let p := -(1:ℝ)/4
  have hf (y : ℝ) (hy : x ≤ y) : HasDerivAt (fun t : ℝ => t^p) (p*y^(p-1)) y :=
    Real.hasDerivAt_rpow_const (.inl (hx.trans_le hy).ne')
  obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^p) (fun t => p*t^(p-1))
    (show x < x+1 by linarith) (fun t ht => (hf t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => hf t ht.1.le)
  rw [show p-1 = -(5:ℝ)/4 by unfold p; norm_num,add_sub_cancel_left,div_one] at h
  have hb := Real.rpow_le_rpow_of_nonpos (hx.trans hy.1) hy.2.le (by norm_num : -(5:ℝ)/4 ≤ 0)
  unfold p at h
  linarith only [hb,h]

theorem birth_power_tail (F : ℕ → ℝ) (hF : Summable F) (C : ℝ) (hC : 0 < C)
    (h : ∀ k, F k ≤ C * ((k:ℝ)+1)^(-(5:ℝ)/4)) (n : ℕ) (hn : 0 < n) :
    (∑' k : ℕ, F (k+n)) ≤ 4*C*(n:ℝ)^(-(1:ℝ)/4) := by
  let g := fun k : ℕ => 4*C*(↑(k+n:ℕ):ℝ)^(-(1:ℝ)/4)
  refine ((summable_nat_add_iff n).mpr hF).tsum_le_of_sum_range_le fun m => ?_
  calc
    ∑ k ∈ Finset.range m, F (k+n) ≤ ∑ k ∈ Finset.range m, (g k - g (k+1)) := by
      apply Finset.sum_le_sum
      intro k _
      refine (h (k+n)).trans ?_
      have hh := mul_le_mul_of_nonneg_left (birth_power_step (k+n:ℕ) (by positivity)) hC.le
      unfold g
      rw [show k+1+n = k+n+1 by omega,Nat.cast_add (k+n) 1,Nat.cast_one]
      linarith only [hh]
    _ = g 0 - g m := Finset.sum_range_sub' g m
    _ ≤ _ := (sub_le_self _ (by unfold g; positivity)).trans_eq (by simp [g])

theorem uniform_late_change_grid (a b Bm : ℝ) (hab : a ≤ b) (hBm : 0 < Bm)
    (f : ∀ d : Icc a b, UniformTilt Bm d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (z : ℕ → Icc a b), Monotone z → ∀ n : ℕ, 0 < n →
      (∑ j ∈ Finset.range s, (LPP.iid LPP.uniformWeights).real
        (lateChange (f (z j)).B (f (z (j+1))).B n)) ≤ C * (n:ℝ)^(-(1:ℝ)/4) := by
  obtain ⟨C,hC,h⟩ := uniform_birth_grid_power a b Bm hab hBm f
  refine ⟨4*C,by positivity,?_⟩
  intro s z hz n hn
  let F := fun j k => (LPP.iid LPP.uniformWeights).real
    (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)
  have hF (j : ℕ) : Summable (F j) :=
    (uniform_separation_identity _ _ (hz (Nat.le_succ j)) _ _
      (f (z j)).buse (f (z (j+1))).buse).1
  calc
    _ = ∑ j ∈ Finset.range s, ∑' k, F j (k+n) := Finset.sum_congr rfl fun j _ =>
      lateChange_rate (f (z j)) (f (z (j+1))) (hz (Nat.le_succ j)) n
    _ = ∑' k, ∑ j ∈ Finset.range s, F j (k+n) :=
      (Summable.tsum_finsetSum (fun j _ => (summable_nat_add_iff n).mpr (hF j))).symm
    _ ≤ _ := birth_power_tail (fun k => ∑ j ∈ Finset.range s, F j k)
      (summable_sum (fun j _ => hF j)) C hC (h s z hz) n hn

#print axioms uniform_late_change_grid
end KpzJumpAudit.FiniteLPP
