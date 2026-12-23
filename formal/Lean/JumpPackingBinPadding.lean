import JumpAncestorBinLossCompact
import JumpAncestorScalePartition

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Simultaneous bin margins, including an arbitrary first time u₀.
Only deterministic geometry is used in choosing the finite box. -/
theorem disjoint_bin_padding (n u₀ W L l Q : ℕ)
    (v : ℝ) (hv : 0 ≤ v  ∧  v ≤ 1)
    (cut m w M : Fin (l^4) → ℕ) (hcut : ∀ j,cut j ≤ n) :
    ∃ i N : ℕ,(L*l)*W ≤ i  ∧  u₀+n ≤ N  ∧  ∀ (j : Fin (l^4)) (u : Fin (Q*l^5)),
      let x := lossAnchor i W (L*l) v (u₀+cut j)+u.val*w j
      M j ≤ x  ∧  u₀+cut j+(2*M j+w j+m j) ≤ N  ∧  x+M j+w j+m j ≤ N := by
  let S := (Finset.univ : Finset (Fin (l^4))).sup fun j=>M j+w j+m j
  let i := (L*l)*W+S
  let N := i+u₀+n+2*S+(Q*l^5)*S
  have hS (j : Fin (l^4)) : M j+w j+m j ≤ S := Finset.le_sup (f:=fun j=>M j+w j+m j) (Finset.mem_univ j)
  refine ⟨i,N,by unfold i;omega,by unfold N;omega,?_⟩
  intro j u
  let x := lossAnchor i W (L*l) v (u₀+cut j)+u.val*w j
  have hmar := loss_anchor_margin i W (L*l) (u₀+cut j) v hv
  have hbase : S ≤ i-(L*l)*W := by unfold i;omega
  have hmul : u.val*w j ≤ (Q*l^5)*S :=
    Nat.mul_le_mul u.isLt.le (by have := hS j;omega)
  have hs := hS j
  have hc := hcut j
  refine ⟨?_,?_,?_⟩
  · change M j ≤ x
    unfold x
    omega
  · unfold N
    omega
  · change x+M j+w j+m j ≤ N
    unfold x N
    omega

/-- Quantifier order for all actual compact-slope bin losses: fix
the strip partition first, then choose one deterministic padded
square for every bin and every candidate family. -/
theorem uniform_disjoint_bin_padding (a₀ e₀ : ℝ) (r : ℕ)
    (HL : ∀ B : ℝ,1 ≤ B  →  ∃ T₀ : ℕ, ∃ p : ℝ,0<p  ∧  ∀ d∈Icc a₀ e₀,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,T₀ ≤ T  → 
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ,∀ N i : ℕ,M ≤  i → i+W+M ≤ N  → 
          p ≤ (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ) :
    ∃ T₀ : ℕ, ∃ δ : ℝ,0<δ  ∧  δ<1  ∧ 
      ∀ d∈Icc a₀ e₀,∀ (n u₀ L l Q : ℕ) (v : ℝ),0 ≤ v → v ≤ 1 → 0<l → 
      l^4 ≤ n → T₀*l^4 ≤ n  → 
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let W := fun t=>timeWidth t (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
      let A := fun t=>timeScale t (μ:Measure ℝᵒᵈ) b d
      ∃ i N : ℕ,(L*l)*W n ≤ i  ∧  u₀+n ≤ N  ∧ 
      ∀ (k : Fin (l^4)) (j : Fin (Q*l^5)),
        let cut := balancedCut n (l^4)
        let m := cut (k.val+1)-cut k.val
        let x := lossAnchor i (W n) (L*l) v (u₀+cut k.val)+j.val*W m
        (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
          (segEvent N (middleWindowPred (u₀+cut k.val) m x (W m) false) b d (-A m)) ≤ δ := by
  obtain ⟨T₀,p,hp,hp',H⟩ := uniform_ancestor_bin_loss_compact a₀ e₀ r HL
  refine ⟨T₀,1-p,by linarith,by linarith,?_⟩
  intro d hd n u₀ L l Q v hv hv' hl hkn hT
  dsimp only
  let μ := LPP.uniformWeights
  let b := intercept (simplex μ) d
  let W := fun t=>timeWidth t (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
  let A := fun t=>timeScale t (μ:Measure ℝᵒᵈ) b d
  let cut := balancedCut n (l^4)
  let m (k : Fin (l^4)) := cut (k.val+1)-cut k.val
  have hmk (k : Fin (l^4)) : T₀ ≤ m k := by
    have hc := (balancedCut_slice n (l^4) k.val).1
    have h₂ : T₀ ≤ n/l^4 := (Nat.le_div_iff_mul_le (Nat.pow_pos hl)).2 hT
    exact h₂.trans hc
  have hc (k : Fin (l^4)) : cut k.val ≤ n := by
    rw [←balancedCut_last n (l^4) (Nat.pow_pos hl)]
    exact balancedCut_mono n (l^4) k.isLt.le
  choose M HM using fun k : Fin (l^4)=>H d hd (m k) (hmk k)
  obtain ⟨i,N,hi,hN,HP⟩ := disjoint_bin_padding n u₀ (W n) L l Q v ⟨hv,hv'⟩
    (fun k=>cut k.val) m (fun k=>W (m k)) M hc
  refine ⟨i,N,hi,hN,?_⟩
  intro k j
  obtain ⟨h₁,h₂,h₃⟩ := HP k j
  exact HM k N (u₀+cut k.val) (lossAnchor i (W n) (L*l) v (u₀+cut k.val)+j.val*W (m k)) h₁ h₂ h₃

#print axioms disjoint_bin_padding
#print axioms uniform_disjoint_bin_padding
end KpzJumpAudit.FiniteLPP
