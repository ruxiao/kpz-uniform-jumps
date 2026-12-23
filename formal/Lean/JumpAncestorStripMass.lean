import JumpAncestorScalePartition

noncomputable section
open Finset
namespace KpzJumpAudit

/-- The summed strip amplitude dominates a linear-in-l whole-path
loss. This does not require any conjectural KPZ exponent. -/
theorem ancestor_strip_mass (A : ℕ→ℝ) (W : ℕ→ℝ) (D E C : ℝ)
    (hD : 0<D) (hE : 0<E) (hC : 0≤C)
    (hA : ∀ n,0<A n) (hW : ∀ n,0≤W n)
    (HR : ∀ h T : ℕ,0<h→h≤T→ W T≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (n l : ℕ) (hl : 0<l) (hkn : l^4≤n) (hlarge : 2*E*C≤l) :
    C*l*A n≤∑ j∈Finset.range (l^4),
      A (balancedCut n (l^4) (j+1)-balancedCut n (l^4) j) := by
  let m (j : ℕ) := balancedCut n (l^4) (j+1)-balancedCut n (l^4) j
  have hp : 0<2*E*(l:ℝ)^2 := by positivity
  have hs : ∀ j∈Finset.range (l^4), A n/(2*E*(l:ℝ)^2)≤A (m j) := by
    intro j hj
    apply (div_le_iff₀ hp).mpr
    have h := (ancestor_slice_scales A W D E hD hE hA hW HR n l j hl hkn (Finset.mem_range.mp hj)).1
    change A n≤2*E*(l:ℝ)^2*A (m j) at h
    simpa only [mul_comm (A (m j))] using h
  have H := Finset.sum_le_sum hs
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
  push_cast at H
  have hl' : 0<(l:ℝ) := by exact_mod_cast hl
  have hleft : C*l*A n≤(l:ℝ)^4*(A n/(2*E*(l:ℝ)^2)) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_right hlarge (show 0≤(l:ℝ)^3*A n from mul_nonneg (by positivity) (hA n).le)
    calc
      _ = (2*E*C)*((l:ℝ)^3*A n) := by ring
      _ ≤ (l:ℝ)*((l:ℝ)^3*A n) := hh
      _ = (l:ℝ)^4*A n := by ring
  exact hleft.trans H

#print axioms ancestor_strip_mass
end KpzJumpAudit
