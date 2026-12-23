import JumpAncestorChosenBins

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- The high-slice/BKR certificate works for an arbitrary finite
family of pairwise disjoint paths, not only paths chosen by the
stationary winner recursion. This is the deterministic counting
step of Lemma 3.2, valid for environment-dependent families. -/
theorem disjoint_family_implies_bins {N : ℕ} {J : Type*}
    (S : Finset J) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n u₀ l Q : ℕ)
    (hl : 0<l) (hQ : 0<Q)
    (cut : ℕ→ℕ) (hcut0 : cut 0=0) (hcutN : cut (l^4)=n) (hm : Monotone cut)
    (w anchor : ℕ→ℕ) (A : ℕ→ℝ)
    (a : J→Segment N)
    (p : ∀ u : J,Path (Seg.len (a u)) ⟨Seg.disp (a u),by have := Seg.dispBound (a u);omega⟩)
    (hlen : ∀ j,Seg.len (a j)=n) (htime : ∀ j,Seg.startTime (a j)=u₀)
    (hcount : l^10≤S.card)
    (hscore : ∀ j∈S, -(∑ k∈Finset.range (l^4),A (cut (k+1)-cut k))≤
      prefixScore (Seg.env (a j) ω) b d (p j) (Seg.len (a j)))
    (hcorr : ∀ j∈S,∀ k<l^4,
      ∃ v : Fin (Q*l^5), anchor k+v.val*w k≤Seg.startPos (a j)+(vertex (p j) (cut k)).2.val ∧
        Seg.startPos (a j)+(vertex (p j) (cut k)).2.val<anchor k+(v.val+1)*w k)
    (hdisj : ∀ j∈S,∀ j'∈S,j≠j'→Disjoint (Seg.pathArrivalSites (a j) (p j)) (Seg.pathArrivalSites (a j') (p j'))) :
    ω ∈ ⋃ u ∈ (Finset.univ : Finset (Fin (l^4) × Fin (Q*l^5))),
      disjointHighPaths (ancestorBinPred (u₀+cut u.1.val) (cut (u.1.val+1)-cut u.1.val)
        (anchor u.1.val+u.2.val*w u.1.val) (w u.1.val))
        b d (-A (cut (u.1.val+1)-cut u.1.val)) (l/Q) := by
  classical
  let loss (k : ℕ) := A (cut (k+1)-cut k)
  let J' := {j // j∈S}
  let S' : Finset J' := Finset.univ
  have hs (j : J') : ∃ k : Fin (l^4), -loss k.val≤
      prefixScore (Seg.env (Seg.subSegment (a j.val) (p j.val) (cut k.val) (cut (k.val+1))
        (hm (by omega)) (by rw [hlen,←hcutN];exact hm (by omega))) ω)
        b d (subPath (p j.val) (cut k.val) (cut (k.val+1)) (hm (by omega))
          (by rw [hlen,←hcutN];exact hm (by omega))) (cut (k.val+1)-cut k.val) := by
    apply Seg.exists_high_actual_slice (a j.val) (p j.val) (l^4) (Nat.pow_pos hl) cut hcut0
      (hcutN.trans (hlen j.val).symm) hm ω b d loss
    exact hscore j.val j.property
  choose k hk using hs
  let a' (j : J') := Seg.subSegment (a j.val) (p j.val) (cut (k j).val) (cut ((k j).val+1))
    (hm (by omega)) (by rw [hlen,←hcutN];exact hm (by omega))
  let p' (j : J') := subPath (p j.val) (cut (k j).val) (cut ((k j).val+1))
    (hm (by omega)) (by rw [hlen,←hcutN];exact hm (by omega))
  have hb (j : J') := hcorr j.val j.property (k j).val (k j).isLt
  choose v hv using hb
  let f (j : J') := (k j,v j)
  let Bins : Finset (Fin (l^4) × Fin (Q*l^5)) := Finset.univ
  let P (u : Fin (l^4) × Fin (Q*l^5)) : Segment N→Prop :=
    ancestorBinPred (u₀+cut u.1.val) (cut (u.1.val+1)-cut u.1.val) (anchor u.1.val+u.2.val*w u.1.val) (w u.1.val)
  let H (u : Fin (l^4) × Fin (Q*l^5)) := -loss u.1.val
  have hS : l^10≤S'.card := by simpa [S',J',Fintype.card_coe] using hcount
  have hB : Bins.card≤Q*l^9 := by
    simp [Bins,Fintype.card_prod]
    calc
      l^4*(Q*l^5)=Q*(l^4*l^5) := by ring
      _=Q*l^9 := by rw [←pow_add]
      _≤Q*l^9 := le_rfl
  have hne : Bins.Nonempty := ⟨(⟨0,Nat.pow_pos hl⟩,⟨0,Nat.mul_pos hQ (Nat.pow_pos hl)⟩),Finset.mem_univ _⟩
  have hP (j : J') (_ : j∈S') : P (f j) (a' j) := by
    refine ⟨?_,rfl,?_⟩
    · change Seg.startTime (a j.val)+cut (k j).val=u₀+cut (k j).val
      rw [htime]
    · change anchor (k j).val+(v j).val*w (k j).val≤Seg.startPos (a j.val)+(vertex (p j.val) (cut (k j).val)).2.val ∧
        Seg.startPos (a j.val)+(vertex (p j.val) (cut (k j).val)).2.val<anchor (k j).val+(v j).val*w (k j).val+w (k j).val
      exact ⟨(hv j).1,by have hh := (hv j).2;rw [Nat.add_mul] at hh;omega⟩
  have hd (j : J') (_ : j∈S') (j' : J') (_ : j'∈S') (hne' : j≠j') :
      Disjoint (Seg.pathArrivalSites (a' j) (p' j)) (Seg.pathArrivalSites (a' j') (p' j')) := by
    have H := hdisj j.val j.property j'.val j'.property (fun h=>hne' (Subtype.ext h))
    exact H.mono (Seg.subSegment_arrivals_subset ..) (Seg.subSegment_arrivals_subset ..)
  exact ancestor_bin_disjoint_witness S' Bins f (fun _ _=>Finset.mem_univ _) l Q hl hQ hne hS hB a' p' P b d H ω hP
    (fun u _=>hk u) hd

#print axioms disjoint_family_implies_bins
end KpzJumpAudit.FiniteLPP
