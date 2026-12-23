import JumpAncestorScalePartition

namespace KpzJumpAudit

/-- Large packing forces strips beyond the fixed positive-loss
threshold. No assertion of a KPZ power exponent is required. -/
theorem packing_long_enough (l L T₀ n W : ℕ)
    (hl : 1≤l) (hT : 1≤T₀) (hlarge : (2*L+3)*T₀<l)
    (hW : W≤n+1) (hcount : l^10≤(2*(L*l)+1)*W+2) :
    l^4≤n ∧ T₀*l^4≤n := by
  have h₁ : 2*(L*l)+1≤(2*L+1)*l := by nlinarith
  have h₂ : (2*(L*l)+1)*W+2≤(2*L+3)*l*(n+1) := by
    have H := Nat.mul_le_mul h₁ hW
    have H' : 2≤2*l*(n+1) := by
      have := Nat.mul_le_mul hl (show 1≤n+1 by omega)
      nlinarith
    nlinarith only [H,H']
  have hm : T₀*l^4≤n := by
    by_contra! hh
    have h₃ : (2*L+3)*l*(n+1)≤(2*L+3)*l*(T₀*l^4) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₄ : (2*L+3)*l*(T₀*l^4)=((2*L+3)*T₀)*l^5 := by ring
    rw [h₄] at h₃
    have h₅ : ((2*L+3)*T₀)*l^5<l*l^5 :=
      Nat.mul_lt_mul_of_pos_right hlarge (by positivity)
    have h₆ : l*l^5≤l^10 := by
      rw [←pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨(by simpa using Nat.mul_le_mul_right (l^4) hT : l^4≤T₀*l^4).trans hm,hm⟩

#print axioms packing_long_enough
end KpzJumpAudit
