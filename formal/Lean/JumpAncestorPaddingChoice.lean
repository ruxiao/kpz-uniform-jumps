import JumpLossWindowCover

noncomputable section
open Classical
namespace KpzJumpAudit.FiniteLPP

/-- Choose one deterministic padded rectangle simultaneously for all
slices and spatial bins. The arbitrary margins need not be bounded in
n or uniform in the slice length, because exact spatial stationarity
removes the eventual choice of rectangle. -/
theorem ancestor_padding_choice (n c W r L l Q : ℕ) (hc : c≤n)
    (hn : 0<n) (v : ℝ) (hv : 0≤v ∧ v≤1)
    (cut m w M : Fin (l^4)→ℕ) (hcut : ∀ j,cut j≤n) :
    ∃ i N : ℕ,n ≤ i ∧ (L*l)*W ≤ i ∧ n≤N ∧ i+c+W+n≤N ∧
      (let x1 := (N:ℝ)-c-(i+W)
       8*(r:ℝ)^2*W+2*W+2*n ≤ x1 ∧ x1+W≤(N:ℝ)-3*n-16*(r:ℝ)^2*W) ∧
      ∀ (j : Fin (l^4)) (u : Fin (Q*l^5)),
        let a := lossAnchor i W (L*l) v (cut j)+u.val*w j
        M j≤a ∧ cut j+(2*M j+w j+m j)≤N ∧ a+M j+w j+m j≤N := by
  let S := (Finset.univ : Finset (Fin (l^4))).sup fun j=>M j+w j+m j
  let i := (L*l)*W+3*n+16*r^2*W+S
  let N := i+c+W+n+8*r^2*W+2*W+2*n+2*S+(Q*l^5)*S
  have hS (j : Fin (l^4)) : M j+w j+m j≤S := Finset.le_sup (f:=fun j=>M j+w j+m j) (Finset.mem_univ j)
  have hi : (L*l)*W ≤ i := by unfold i;omega
  refine ⟨i,N,by unfold i;omega,hi,by unfold N;omega,by unfold N;omega,?_,?_⟩
  · dsimp only
    constructor
    · have he : i+c+W+(8*r^2*W+2*W+2*n)≤N := by unfold N;omega
      have hh : (i:ℝ)+c+W+(8*(r:ℝ)^2*W+2*W+2*n)≤N := by exact_mod_cast he
      push_cast
      linarith
    · have hh : 3*n+16*r^2*W ≤ i+c := by unfold i;omega
      have hh' : (3:ℝ)*n+16*(r:ℝ)^2*W≤(i:ℝ)+c := by exact_mod_cast hh
      push_cast
      linarith
  · intro j u
    let a := lossAnchor i W (L*l) v (cut j)+u.val*w j
    have hmar := loss_anchor_margin i W (L*l) (cut j) v hv
    have hbase : S ≤ i-(L*l)*W := by unfold i;omega
    have h1 : M j≤a := by unfold a;have := hS j;omega
    have h2 : cut j+(2*M j+w j+m j)≤N := by
      have := hS j
      have := hcut j
      unfold N
      omega
    have hmul : u.val*w j≤(Q*l^5)*S :=
      Nat.mul_le_mul u.isLt.le (by have := hS j;omega)
    have h3 : a+M j+w j+m j≤N := by
      unfold a N
      have := hcut j
      have := hS j
      omega
    exact ⟨h1,h2,h3⟩

#print axioms ancestor_padding_choice
end KpzJumpAudit.FiniteLPP
