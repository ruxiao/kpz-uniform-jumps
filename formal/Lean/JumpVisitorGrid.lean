import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace KpzJumpAudit.FiniteLPP

/-- Closed width-W windows with a common integer grid, including both
test terminals, strictly surround a visiting corridor of radius R W. -/
theorem visitor_grid (W m : ℕ) (hW : 0< W)
  (L U R : ℝ) (hR : 0≤  R) (hwidth : U-L≤  (m:ℝ)*W) :
  ∃ (j : ℤ) (M : ℕ), 0< M ∧ (M:ℝ)≤  2*R+m+5 ∧
    (j:ℝ)+R*W<L ∧ U< ((j+(M:ℤ)*W:ℤ):ℝ)-R*W ∧
    ∀ x : ℤ,j≤  x→x≤  j+(M:ℤ)*W→
      ∃ k : Fin M,j+(k.val:ℤ)*W≤  x ∧ x≤  j+(k.val:ℤ)*W+W := by
  let n := ⌈R⌉₊+1
  let j := ⌊L⌋-(n:ℤ)*W
  let M := 2*n+m+1
  have hn : R< (n:ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.le_ceil R]
  have hn' : (n:ℝ)≤  R+2 := by
    dsimp [n]
    push_cast
    linarith [Nat.ceil_lt_add_one hR]
  have hW' : (1:ℝ)≤  W := by exact_mod_cast hW
  have hlf := Int.floor_le L
  have hfl := Int.lt_floor_add_one L
  refine ⟨j,M,by dsimp [M];omega,?_,?_,?_,?_⟩
  · dsimp [M];push_cast;linarith
  · dsimp [j];push_cast
    nlinarith [mul_pos (sub_pos.mpr hn) (show (0:ℝ)< W by positivity)]
  · dsimp [j,M];push_cast
    nlinarith [mul_pos (sub_pos.mpr hn) (show (0:ℝ)< W by positivity)]
  · intro x hx hx'
    let z : ℤ := x-j
    let w : ℤ := W
    have hw : 0< w := by dsimp [w]; exact_mod_cast hW
    have hz : 0≤ z := by dsimp [z];omega
    have htop : z≤ (M:ℤ)*w := by dsimp [z,w];omega
    have hM : 0< M := by dsimp [M];omega
    by_cases heq : z=(M:ℤ)*w
    · refine ⟨⟨M-1, by omega⟩,?_ ,?_⟩
      · have hcast : ((M-1:ℕ):ℤ)=(M:ℤ)-1 := by omega
        change j+((M-1:ℕ):ℤ)*w≤ x
        rw [hcast,sub_mul,one_mul]
        omega
      · have hcast : ((M-1:ℕ):ℤ)=(M:ℤ)-1 := by omega
        change x≤ j+((M-1:ℕ):ℤ)*w+w
        rw [hcast,sub_mul,one_mul]
        omega
    · let k := z/w
      have hk0 : 0≤ k := Int.ediv_nonneg hz hw.le
      have hkM : k< (M:ℤ) := (Int.ediv_lt_iff_lt_mul hw).2 (lt_of_le_of_ne htop heq)
      have hkcast : (k.toNat:ℤ)=k := Int.toNat_of_nonneg hk0
      have hdiv := Int.mul_ediv_add_emod z w
      have hmod0 := Int.emod_nonneg z (by omega : w≠ 0)
      have hmodW := Int.emod_lt_of_pos z hw
      refine ⟨⟨k.toNat,by omega⟩,?_ ,?_⟩
      · change j+(k.toNat:ℤ)*w≤ x
        rw [hkcast]
        dsimp [k]
        rw [mul_comm]
        omega
      · change x≤ j+(k.toNat:ℤ)*w+w
        rw [hkcast]
        dsimp [k]
        rw [mul_comm (z/w) w]
        dsimp [z] at hdiv hmod0 hmodW ⊢; omega

#print axioms visitor_grid
end KpzJumpAudit.FiniteLPP
