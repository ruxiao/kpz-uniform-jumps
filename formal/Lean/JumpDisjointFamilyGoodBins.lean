import JumpDisjointFamilyBins
import JumpAncestorBins
import JumpAncestorStripMass

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Arbitrary disjoint actual paths with common moving corridor and
linear-in-l score loss give the l^10 packing certificate in a single
strip/bin. The scale comparison and balanced partition fix all bins
before the weight-dependent paths are selected. -/
theorem disjoint_family_good_bins {N : ℕ} {J : Type*}
    (S : Finset J) (ω : Site N→ℝᵒᵈ) (b d v : ℝ) (hv : 0≤v ∧ v≤1)
    (n u₀ i l L Q : ℕ) (hl:0<l) (hQ:0<Q) (hkn:l^4≤n)
    (W : ℕ→ℕ) (A : ℕ→ℝ) (D E C : ℝ) (hD:0<D) (hE:0<E) (hC:0≤C)
    (hA:∀ t,0<A t) (hW:∀ t,0<W t)
    (HR : ∀ h T : ℕ,0<h→h≤T→(W T:ℝ)≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (hlarge : 2*E*C ≤ l) (hi : (L*l)*W n ≤ i)
    (cover : ∀ w : ℕ,0<w→(W n:ℝ)≤2*D*(l:ℝ)^4*w→(2*(L*l)+1)*W n+2≤(Q*l^5)*w)
    (a : J→Segment N)
    (p : ∀ j : J,Path (Seg.len (a j)) ⟨Seg.disp (a j),by have := Seg.dispBound (a j);omega⟩)
    (hlen : ∀ j,Seg.len (a j)=n) (htime : ∀ j,Seg.startTime (a j)=u₀)
    (hcount : l^10≤S.card)
    (hscore : ∀ j∈S,-C*l*A n≤prefixScore (Seg.env (a j) ω) b d (p j) (Seg.len (a j)))
    (hcorr : ∀ j∈S,∀ t≤n,
      let x := (Seg.startPos (a j)+(vertex (p j) t).2.val:ℕ)
      (i:ℝ)-(L*l)*W n≤(x:ℝ)-v*((u₀:ℝ)+t) ∧
        (x:ℝ)-v*((u₀:ℝ)+t)≤(i:ℝ)+((L*l:ℕ)+1)*W n)
    (hdisj : ∀ j∈S,∀ j'∈S,j≠j'→Disjoint (Seg.pathArrivalSites (a j) (p j)) (Seg.pathArrivalSites (a j') (p j'))) :
    let cut := balancedCut n (l^4)
    let w (j : ℕ) := W (cut (j+1)-cut j)
    let anchor (j : ℕ) := lossAnchor i (W n) (L*l) v (u₀+cut j)
    ω ∈ ⋃ u ∈ (Finset.univ : Finset (Fin (l^4) × Fin (Q*l^5))),
      disjointHighPaths (ancestorBinPred (u₀+cut u.1.val) (cut (u.1.val+1)-cut u.1.val)
        (anchor u.1.val+u.2.val*w u.1.val) (w u.1.val))
        b d (-A (cut (u.1.val+1)-cut u.1.val)) (l/Q) := by
  dsimp only
  let cut := balancedCut n (l^4)
  let w (j : ℕ) := W (cut (j+1)-cut j)
  let anchor (j : ℕ) := lossAnchor i (W n) (L*l) v (u₀+cut j)
  have hc0 : cut 0=0 := balancedCut_zero _ _
  have hcN : cut (l^4)=n := balancedCut_last _ _ (Nat.pow_pos hl)
  have hm : Monotone cut := balancedCut_mono _ _
  have hposW (t : ℕ) : 0≤(W t:ℝ) := by positivity
  have hsum := ancestor_strip_mass A (fun t=>(W t:ℝ)) D E C hD hE hC hA hposW HR n l hl hkn hlarge
  apply disjoint_family_implies_bins S ω b d n u₀ l Q hl hQ cut hc0 hcN hm w anchor A a p hlen htime hcount _ _ hdisj
  · intro j hj
    have H := hscore j hj
    have H' : -(∑ k∈Finset.range (l^4),A (cut (k+1)-cut k))≤ -C*l*A n := by
      linarith only [hsum]
    exact H'.trans H
  · intro j hj k hk
    have ht : cut k≤n := by rw [←hcN];exact hm hk.le
    let x := Seg.startPos (a j)+(vertex (p j) (cut k)).2.val
    have hratio := (ancestor_slice_scales A (fun t=>(W t:ℝ)) D E hD hE hA hposW HR n l k hl hkn hk).2
    have hx := hcorr j hj (cut k) ht
    exact ancestor_bin_at i (W n) (L*l) (w k) (Q*l^5) (u₀+cut k) v hv hi (hW _)
      (cover _ (hW _) hratio) x (by push_cast;simpa only [Nat.cast_mul] using hx)

#print axioms disjoint_family_good_bins
end KpzJumpAudit.FiniteLPP
