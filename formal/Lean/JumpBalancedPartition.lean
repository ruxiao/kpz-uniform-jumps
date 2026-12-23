import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace KpzJumpAudit

def balancedCut (n k j : ℕ) : ℕ := j*(n/k)+min j (n%k)

theorem balancedCut_zero (n k : ℕ) : balancedCut n k 0=0 := by simp [balancedCut]

theorem balancedCut_last (n k : ℕ) (hk : 0<k) : balancedCut n k k=n := by
  have hm := Nat.mod_lt n hk
  have h := Nat.mod_add_div n k
  unfold balancedCut
  rw [min_eq_right hm.le]
  omega

theorem balancedCut_mono (n k : ℕ) : Monotone (balancedCut n k) := by
  intro i j hij
  unfold balancedCut
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hij) (min_le_min_right _ hij)

theorem balancedCut_slice (n k j : ℕ) :
    n/k≤balancedCut n k (j+1)-balancedCut n k j ∧
    balancedCut n k (j+1)-balancedCut n k j≤n/k+1 := by
  unfold balancedCut
  rw [Nat.add_mul]
  by_cases h : j<n%k
  · rw [min_eq_left h.le,min_eq_left (by omega : j+1≤n%k)]
    omega
  · rw [min_eq_right (by omega : n%k≤j),min_eq_right (by omega : n%k≤j+1)]
    omega

/-- At most l^4 balanced time strips, each has length tending to
infinity uniformly when l^10≤W+1≤n+2. -/
theorem ancestor_strip_length_lower (n W l : ℕ) (hl : 2≤l)
    (hW : W≤n+1) (hbig : l^10≤W+1) (j : ℕ) :
    l^6-1≤balancedCut n (l^4) (j+1)-balancedCut n (l^4) j := by
  have hp : 0<l^4 := Nat.pow_pos (by omega)
  have h4 : 2≤l^4 := by
    have h := Nat.pow_le_pow_left (show 2≤l by omega) 4
    omega
  have hprod : l^6*l^4=l^10 := by rw [←pow_add]
  have hN : l^10≤n+2 := by omega
  have h1 : (l^6-1)*l^4≤n := by
    have h6 : 1≤l^6 := Nat.pow_pos (by omega)
    rw [Nat.sub_mul,hprod,one_mul]
    omega
  exact ((Nat.le_div_iff_mul_le hp).2 h1).trans (balancedCut_slice n (l^4) j).1

#print axioms balancedCut_slice
#print axioms ancestor_strip_length_lower
end KpzJumpAudit
