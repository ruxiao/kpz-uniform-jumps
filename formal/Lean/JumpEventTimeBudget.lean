import JumpLateChange

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set Real
namespace KpzJumpAudit.FiniteLPP

/-- The depth cutoff is chosen before the probability y. Its cost is
linear in u and the remaining dyadic tail is at most u to the power -p. -/
theorem event_time_budget (p : ℕ) (C D : ℝ) (hC : 0<C) (hD : 0<D) :
    ∃ K : ℝ, 0<K ∧ ∀ u : ℝ, 1≤u → ∃ N : ℕ, ∀ y : ℝ, 0≤y →
      D * ((↑(2^(N+1):ℕ):ℝ)^(-(1:ℝ)/4)) + ((N:ℝ)+1) * (C * (u^(p+1)*y + 1/u^p)) ≤
      K * (u^(p+2)*y + u/u^p) := by
  refine ⟨D+(8*(p:ℝ)+1)*C,by positivity,?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith
  let n := ⌈u⌉₊
  let N := 4*p*n
  have hb : u ≤ (2:ℝ)^n := (Nat.le_ceil u).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  have hN : (N:ℝ)+1 ≤ (8*(p:ℝ)+1)*u := by
    have hn : (n:ℝ) ≤ 2*u := (Nat.ceil_lt_add_one hu0.le).le.trans (by linarith)
    dsimp only [N]
    push_cast
    nlinarith only [hu,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) p)]
  have hbase : (u^p)^4 ≤ (↑(2^(N+1):ℕ):ℝ) := by
    push_cast
    calc
      _ ≤ (((2:ℝ)^n)^p)^4 := pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ hu0.le hb _) _
      _ = (2:ℝ)^N := by rw [←pow_mul,←pow_mul]; unfold N; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
  have hd : (↑(2^(N+1):ℕ):ℝ)^(-(1:ℝ)/4) ≤ u/u^p := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num :
      -(1:ℝ)/4 ≤ 0)).trans ?_
    rw [neg_div, Real.rpow_neg (by positivity),
      ←Real.rpow_natCast_mul (show 0 ≤ u^p by positivity)]
    norm_num
    exact (one_div _).symm.le.trans (div_le_div_of_nonneg_right hu (by positivity))
  refine ⟨N,?_⟩
  intro y hy
  have hdy := hd.trans (le_add_of_nonneg_left (show 0 ≤ u^(p+2)*y by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left hdy hD.le)
    (mul_le_mul_of_nonneg_right hN (show 0≤C * (u^(p+1)*y + 1/u^p) by positivity))).trans_eq ?_
  rw [pow_succ u (p+1)]
  ring

theorem event_tail_from_budget (K u y : ℝ) (p : ℕ) (hK : 0<K) (hu : 1≤u)
    (h : 2*K*u^(p+2)*y ≤ K * (u^(p+2)*y + u/u^p)) :
    y ≤ 1/u^(2*p+1) := by
  have hu0 : 0 < u := by linarith
  have h₁ : u^(p+2)*y ≤ u/u^p := by
    apply (mul_le_mul_iff_right₀ hK).mp
    linarith only [h]
  have h₂ := (le_div_iff₀ (by positivity : 0 < u^p)).mp h₁
  apply (le_div_iff₀ (by positivity : 0 < u^(2*p+1))).mpr
  apply (mul_le_mul_iff_right₀ hu0).mp
  rw [mul_one,show 2*p+1 = p+p+1 by omega,pow_succ,pow_add]
  rw [pow_succ,pow_succ] at h₂
  linarith only [h₂]

#print axioms event_time_budget
#print axioms event_tail_from_budget
end KpzJumpAudit.FiniteLPP
