import JumpPackingLongEnough
import JumpPackingCorridorCard
import JumpDisjointFamilyUniformBinTail

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Actual finite iid Uniform packing bound at every positive
restriction length, including the case when strips would otherwise
be too short for the common loss theorem. The bad event is a
simultaneous confinement/score event, not a statement about a
randomly selected geodesic. -/
theorem finite_packing_tail {N : ℕ} {J : Type*} (b d v : ℝ) (hv : 0≤v ∧ v≤1)
    (n u₀ i l L Q T₀ : ℕ) (hn : 0<n) (hl : 0<l) (hQ : 0<Q) (hT : 1≤T₀)
    (hln : (2*L+3)*T₀<l)
    (W : ℕ→ℕ) (A : ℕ→ℝ) (D E C : ℝ) (hD:0<D) (hE:0<E) (hC:0≤C)
    (hA:∀ t,0<A t) (hW:∀ t,0<W t) (hWn : W n≤n+1)
    (HR : ∀ h T : ℕ,0<h→h≤T→(W T:ℝ)≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (hlarge : 2*E*C ≤ l) (hi : (L*l)*W n ≤ i)
    (cover : ∀ w : ℕ,0<w→(W n:ℝ)≤2*D*(l:ℝ)^4*w→(2*(L*l)+1)*W n+2≤(Q*l^5)*w)
    (δ ε : ℝ) (hδ : 0≤δ)
    (bad many : Set (Site N→ℝᵒᵈ))
    (hbad : (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real bad≤ε)
    (hprob : T₀*l^4≤n → ∀ (k : Fin (l^4)) (j : Fin (Q*l^5)),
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
  by_cases ht : T₀*l^4≤n
  · have hkn : l^4≤n := (by simpa using Nat.mul_le_mul_right (l^4) hT : l^4≤T₀*l^4).trans ht
    exact disjoint_family_uniform_bin_tail b d v hv n u₀ i l L Q hl hQ hkn W A D E C hD hE hC hA hW HR hlarge hi cover δ ε hδ bad many hbad (hprob ht) Hgood
  · have hsub : many⊆bad := by
      intro ω hω
      by_contra hb
      obtain ⟨S,a,p,hlen,htime,hcount,hscore,hcorr,hdisj⟩ := Hgood ω hω hb
      have H := disjoint_corridor_card S n u₀ i (L*l) (W n) hn hi v hv a p hlen htime
        (fun j hj=>by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hcorr j hj 1 (by omega)) hdisj
      exact ht (packing_long_enough l L T₀ n (W n) (by omega) hT hln hWn (hcount.trans H)).2
    exact ((measureReal_mono (μ:=Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))) hsub).trans hbad).trans
      (le_add_of_nonneg_right (by positivity))

#print axioms finite_packing_tail
end KpzJumpAudit.FiniteLPP
