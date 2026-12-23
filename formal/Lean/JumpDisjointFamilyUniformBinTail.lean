import JumpDisjointFamilyTail
import JumpAncestorBinLossCompact

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- The deterministic packing certificate and actual iid Uniform
BKR bound, with a single common loss probability and explicit padding.
No independence of the environment-selected restrictions is assumed. -/
theorem disjoint_family_uniform_bin_tail {N : ℕ} {J : Type*}
    (b d v : ℝ) (hv : 0≤v ∧ v≤1)
    (n u₀ i l L Q : ℕ) (hl:0<l) (hQ:0<Q) (hkn:l^4≤n)
    (W : ℕ→ℕ) (A : ℕ→ℝ) (D E C : ℝ) (hD:0<D) (hE:0<E) (hC:0≤C)
    (hA:∀ t,0<A t) (hW:∀ t,0<W t)
    (HR : ∀ h T : ℕ,0<h→h≤T→(W T:ℝ)≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (hlarge : 2*E*C ≤ l) (hi : (L*l)*W n ≤ i)
    (cover : ∀ w : ℕ,0<w→(W n:ℝ)≤2*D*(l:ℝ)^4*w→(2*(L*l)+1)*W n+2≤(Q*l^5)*w)
    (δ ε : ℝ) (hδ : 0≤δ)
    (bad many : Set (Site N→ℝᵒᵈ))
    (hbad : (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real bad≤ε)
    (hprob : ∀ (k : Fin (l^4)) (j : Fin (Q*l^5)),
      let cut := balancedCut n (l^4)
      let m := cut (k.val+1)-cut k.val
      let x := lossAnchor i (W n) (L*l) v (u₀+cut k.val)+j.val*W m
      (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real
        (segEvent N (middleWindowPred (u₀+cut k.val) m x (W m) false) b d (-A m))≤δ)
    (Hgood : ∀ ω∈many,ω∉bad→
      ∃ (S : Finset J) (a : J→Segment N)
          (p : ∀ j : J,Path (Seg.len (a j)) ⟨Seg.disp (a j),by have := Seg.dispBound (a j);omega⟩),
        (∀ j,Seg.len (a j)=n) ∧ (∀ j,Seg.startTime (a j)=u₀) ∧ l^10≤S.card ∧
        (∀ j∈S,-C*l*A n≤prefixScore (Seg.env (a j) ω) b d (p j) (Seg.len (a j))) ∧
        (∀ j∈S,∀ t≤n,
          let x := (Seg.startPos (a j)+(vertex (p j) t).2.val:ℕ)
          (i:ℝ)-(L*l)*W n≤(x:ℝ)-v*((u₀:ℝ)+t) ∧
            (x:ℝ)-v*((u₀:ℝ)+t)≤(i:ℝ)+((L*l:ℕ)+1)*W n) ∧
        (∀ j∈S,∀ j'∈S,j≠j'→Disjoint (Seg.pathArrivalSites (a j) (p j)) (Seg.pathArrivalSites (a j') (p j')))) :
    (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real many≤
      ε+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q) := by
  let cut := balancedCut n (l^4)
  let m (k : ℕ) := cut (k+1)-cut k
  let x (k j : ℕ) := lossAnchor i (W n) (L*l) v (u₀+cut k)+j*W (m k)
  let B : Finset (Fin (l^4)×Fin (Q*l^5)) := Finset.univ
  let P (u : Fin (l^4)×Fin (Q*l^5)) : Segment N→Prop := ancestorBinPred (u₀+cut u.1.val) (m u.1.val) (x u.1.val u.2.val) (W (m u.1.val))
  let H (u : Fin (l^4)×Fin (Q*l^5)) := -A (m u.1.val)
  have hp (j : Fin (l^4)×Fin (Q*l^5)) (_ : j∈B) :
      (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real (segEvent N (P j) b d (H j))≤δ := by
    exact hprob j.1 j.2
  have hinc : many⊆bad∪⋃ j∈B,disjointHighPaths (P j) b d (H j) (l/Q) := by
    intro ω hω
    by_cases hb : ω∈bad
    · exact Or.inl hb
    · right
      obtain ⟨S,a,p,hlen,htime,hcount,hscore,hcorr,hdisj⟩ := Hgood ω hω hb
      exact disjoint_family_good_bins S ω b d v hv n u₀ i l L Q hl hQ hkn W A D E C hD hE hC hA hW HR hlarge hi cover a p hlen htime hcount hscore hcorr hdisj
  have h := disjoint_family_tail (LPP.uniformWeights:Measure ℝ) B P b d H δ ε hδ (l/Q) bad many hbad hp hinc
  have hcard : (B.card:ℝ)=(Q:ℝ)*(l:ℝ)^9 := by
    simp [B,Fintype.card_prod]
    push_cast
    rw [show (9:ℕ)=4+5 by norm_num,pow_add]
    ring
  rw [hcard] at h
  exact h

#print axioms disjoint_family_uniform_bin_tail
end KpzJumpAudit.FiniteLPP
