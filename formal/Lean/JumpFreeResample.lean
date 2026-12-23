import JumpScoreResample

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem endpoint_le_free (n : ℕ) (ω : Site n → ℝᵒᵈ) (b d : ℝ) (y : Fin (n+1)) :
    endpointScore y ω b d ≤ freeScore n ω b d := by
  unfold freeScore
  exact freeScore_ge_endpoint y ω b d

theorem freeScore_mono_real {n : ℕ} (b d : ℝ) {ω ω' : Site n → ℝᵒᵈ}
    (h : ∀ v, OrderDual.ofDual (ω v) ≤ OrderDual.ofDual (ω' v)) :
    freeScore n ω b d ≤ freeScore n ω' b d := by
  obtain ⟨y, hy⟩ := freeScore_attained n ω b d
  rw [hy]
  exact (endpointScore_mono_real y b d h).trans (endpoint_le_free n ω' b d y)

theorem freeScore_resample_cov_nonnegative {n : ℕ} (b d : ℝ)
    (ω : Site n → ℝᵒᵈ) (v : Site n) (u : ℝ) :
    0 ≤ (freeScore n (Function.update ω v (OrderDual.toDual u)) b d-freeScore n ω b d)*
      (u-OrderDual.ofDual (ω v)) := by
  by_cases h : OrderDual.ofDual (ω v)≤u
  · apply mul_nonneg _ (sub_nonneg.mpr h)
    apply sub_nonneg.mpr
    apply freeScore_mono_real
    intro w
    by_cases hw : w=v
    · subst w; simpa using h
    · simp [Function.update_of_ne hw]
  · have h' : u≤OrderDual.ofDual (ω v) := le_of_lt (lt_of_not_ge h)
    apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr h')
    apply sub_nonpos.mpr
    apply freeScore_mono_real
    intro w
    by_cases hw : w=v
    · subst w; simpa using h'
    · simp [Function.update_of_ne hw]

/-- The covariance product bound holds for the actual free endpoint,
not just for a preassigned terminal. -/
theorem free_visited_resample_cov_lower {n : ℕ} {y : Fin (n+1)} (b d : ℝ)
    (ω : Site n → ℝᵒᵈ) (p : Path n y) (hp : freeScore n ω b d=prefixScore ω b d p n)
    (i : ℕ) (hi : i<n) (u : ℝ) :
    let v := vertex p (i+1)
    (max 0 (u-OrderDual.ofDual (ω v)))^2≤
      (freeScore n (Function.update ω v (OrderDual.toDual u)) b d-freeScore n ω b d)*
        (u-OrderDual.ofDual (ω v)) := by
  dsimp only
  let v := vertex p (i+1)
  by_cases h : OrderDual.ofDual (ω v)≤u
  · have hpath := path_resample_exact p ω b d u i hi
    have hb := (endpointScore_le_iff y (Function.update ω v (OrderDual.toDual u)) b d _).mp le_rfl p
    have hc := endpoint_le_free n (Function.update ω v (OrderDual.toDual u)) b d y
    rw [hpath,←hp] at hb
    have hh := mul_le_mul_of_nonneg_right (show u-OrderDual.ofDual (ω v)≤
      freeScore n (Function.update ω v (OrderDual.toDual u)) b d-freeScore n ω b d by linarith only [hb,hc])
      (sub_nonneg.mpr h)
    rw [max_eq_right (sub_nonneg.mpr h),pow_two]
    exact hh
  · rw [max_eq_left (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))]
    simpa using freeScore_resample_cov_nonnegative b d ω v u

#print axioms free_visited_resample_cov_lower
end KpzJumpAudit.FiniteLPP
