import Mathlib.Tactic

namespace KpzJumpAudit.FiniteLPP

theorem explicit_window_padding (r T W c : ℕ) :
    let i := 3*T+16*r^2*W
    let P := 8*r^2*W+2*W+2*T
    let N := c+i+W+P
    T≤ N ∧ i+c+W+T≤ N ∧ T≤ i ∧
    (let x1 := (N:ℝ)-c-(i+W)
     8*(r:ℝ)^2*W+2*W+2*T≤ x1 ∧ x1+W≤ (N:ℝ)-3*T-16*(r:ℝ)^2*W) := by
  dsimp
  refine ⟨by omega,by omega,by omega,?_⟩
  push_cast
  constructor <;> nlinarith [show 0≤ (r:ℝ)^2*W by positivity, Nat.cast_nonneg (α:=ℝ) c]

theorem int_window_preimage (i c W : ℕ) (j x : ℤ)
    (hx : j≤ x) (hx' : x≤ j+W) :
    ∃ y : ℕ,i+c≤ y ∧ y≤ i+c+W ∧ (y:ℤ)+(j-((i:ℤ)+c))=x := by
  let z : ℤ := x-j+i+c
  have hz : 0≤ z := by dsimp [z]; omega
  have hcast : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hz
  exact ⟨z.toNat,by omega,by omega,by dsimp [z] at *; omega⟩

#print axioms explicit_window_padding
#print axioms int_window_preimage
end KpzJumpAudit.FiniteLPP
