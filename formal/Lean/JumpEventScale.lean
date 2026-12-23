import JumpEventMoment

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {a b : ℝ} {r : ℕ} {C₁ C₂ C₃ : ℝ}

theorem birthScale_double (m : ℕ) (d : ℝ) : birthScale (2*m) d ≤ 2*birthScale m d := by
  let μ := LPP.uniformWeights
  let hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have H := @timeScale_subadditive μ hd uniform_unit_ae (intercept (simplex μ) d) d (3*m) (3*m)
  unfold birthScale
  rw [show 3*(2*m) = 3*m+3*m by omega]
  unfold μ at H
  linarith only [H]

theorem BirthScaleComparison.width_pos (h : BirthScaleComparison a b r C₁ C₂ C₃)
    (m : ℕ) (hm : 0 < m) (d : Icc a b) : 0 < birthWidth r m d := by
  by_contra! hn
  have hh := (h m hm d).2.1
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero,mul_zero] at hh
  nlinarith [birthScale_ge_one m d]

theorem BirthScaleComparison.bound (h : BirthScaleComparison a b r C₁ C₂ C₃)
    (h₂ : 0 < C₂) (m : ℕ) (hm : 0 < m) (d : Icc a b) :
    birthScale m d ≤ C₂*↑(3*m+1:ℕ) := by
  have hw : (birthWidth r m d : ℝ) ≤ ↑(3*m+1:ℕ) := by
    apply Nat.cast_le.mpr
    unfold birthWidth timeWidth timeBand
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  exact (show birthScale m d ≤ birthScale m d ^ 2 by nlinarith [birthScale_ge_one m d]).trans
    ((h m hm d).2.1.trans (mul_le_mul_of_nonneg_left hw h₂.le))

def eventRadius (ε C₃ : ℝ) (m : ℕ) (d : ℝ) : ℝ := (ε/(2*C₃))/birthScale m d

theorem BirthScaleComparison.radius (h : BirthScaleComparison a b r C₁ C₂ C₃)
    (h₃ : 0 < C₃) (ε : ℝ) (hε : 0 < ε) (m n : ℕ) (hm : 0 < m)
    (hn : n=m ∨ n=2*m) (d : Icc a b) :
    eventRadius ε C₃ m d ≤ ε * birthScale n d / birthWidth r n d := by
  have hn' : 0 < n := by omega
  have hA := zero_lt_one.trans_le (birthScale_ge_one m d)
  have hB := zero_lt_one.trans_le (birthScale_ge_one n d)
  have hu : birthScale n d ≤ 2*birthScale m d := by
    rcases hn with rfl | rfl
    · linarith
    · exact birthScale_double _ _
  have hw : 0 < (birthWidth r n d:ℝ) := by exact_mod_cast h.width_pos n hn' d
  unfold eventRadius
  rw [div_div,div_le_div_iff₀ (by positivity) hw]
  calc
    _ ≤ ε*(C₃*birthScale n d^2) := mul_le_mul_of_nonneg_left (h n hn' d).2.2 hε.le
    _ = ε*C₃*birthScale n d * birthScale n d := by ring
    _ ≤ ε*C₃*birthScale n d * (2*birthScale m d) := by gcongr
    _ = _ := by ring

theorem event_interpolate (A c B K X y u : ℝ) (p : ℕ)
    (hA : 0 < A) (hc : 0 < c) (hB : 0 ≤ B) (hK : 0 ≤ K) (hy : 0 ≤ y) (hu : 1 ≤ u)
    (hmean : A^2*X ≤ B) (hmoment : X ≤ u*y + K/u^(2*p)) :
    X ≤ ((B+K+1)/c * (u^(p+1)*y + 1/u^p)) * (c/A) := by
  have hu' : 0 < u := by linarith
  rw [show ((B+K+1)/c * (u^(p+1)*y + 1/u^p)) * (c/A) =
      (B+K+1) * (u^(p+1)*y + 1/u^p) / A by field_simp]
  apply (le_div_iff₀ hA).mpr
  rcases le_total (u^p) A with hh | hh
  · calc
      X*A ≤ B/A := (le_div_iff₀ hA).mpr (by linarith only [hmean])
      _ ≤ B/u^p := by gcongr
      _ = B*(1/u^p) := by ring
      _ ≤ _ := by
        apply mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity)) (by positivity)
        positivity
  · calc
      X*A ≤ (u*y + K/u^(2*p))*A := by gcongr
      _ ≤ (u*y + K/u^(2*p))*u^p := by gcongr
      _ = u^(p+1)*y + K*(1/u^p) := by rw [mul_comm 2 p,pow_mul,pow_succ u p]; field_simp
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left (by positivity) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

#print axioms birthScale_double
#print axioms BirthScaleComparison.radius
#print axioms event_interpolate
end KpzJumpAudit.FiniteLPP
