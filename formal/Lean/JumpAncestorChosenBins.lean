import JumpAncestorCountDef
import JumpAncestorBinWitness
import JumpWinnerDisjoint

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def ancestorBinPred {N : ℕ} (u m i w : ℕ) (a : Segment N) : Prop :=
  Seg.startTime a=u ∧ Seg.len a=m ∧ i≤Seg.startPos a ∧ Seg.startPos a < i+w

/-- For each distinct actual ancestor choose one terminal and one actual
high slice. All certifying arrivals are inherited from pairwise
disjoint full winning paths. -/
theorem ancestor_count_implies_bins {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ)
    (n x W l Q : ℕ) (hn : n≤N) (hx : x+W+n≤N)
    (hl : 0<l) (hQ : 0<Q)
    (cut : ℕ→ℕ) (hcut0 : cut 0=0) (hcutN : cut (l^4)=n) (hm : Monotone cut)
    (w anchor : ℕ→ℕ) (A : ℕ→ℝ)
    (hcount : l^10≤ancestorCount Z ω b d n x W)
    (hscore : ∀ (j : ℕ) (hj : j≤W),
      -(∑ k∈Finset.range (l^4),A (cut (k+1)-cut k))≤
        prefixScore (Seg.env (winnerSegment Z ω b d n (x+j) hn (by omega)) ω)
          b d (winnerPath Z ω b d n (x+j) hn (by omega)) n)
    (hcorr : ∀ j≤W,∀ k<l^4,
      ∃ u : Fin (Q*l^5), anchor k+u.val*w k≤
        winningPosition (winnerParent Z ω b d) n (x+j) (cut k) ∧
        winningPosition (winnerParent Z ω b d) n (x+j) (cut k)<anchor k+(u.val+1)*w k) :
    ω ∈ ⋃ u ∈ (Finset.univ : Finset (Fin (l^4) × Fin (Q*l^5))),
      disjointHighPaths (ancestorBinPred (cut u.1.val) (cut (u.1.val+1)-cut u.1.val)
        (anchor u.1.val+u.2.val*w u.1.val) (w u.1.val))
        b d (-A (cut (u.1.val+1)-cut u.1.val)) (l/Q) := by
  let origins := (Finset.range (W+1)).image (fun j=>winnerOrigin Z ω b d n (x+j))
  let J := {a // a∈origins}
  let S : Finset J := Finset.univ
  have hj (a : J) : ∃ j : ℕ, j≤W ∧ winnerOrigin Z ω b d n (x+j)=a.val := by
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp a.property
    exact ⟨j,by have := Finset.mem_range.mp hj;omega,he⟩
  choose j hj hj' using hj
  let a (u : J) := winnerSegment Z ω b d n (x+j u) hn (by have := hj u;omega)
  let p (u : J) := winnerPath Z ω b d n (x+j u) hn (by have := hj u;omega)
  let loss (k : ℕ) := A (cut (k+1)-cut k)
  have hs (u : J) : ∃ k : Fin (l^4), -loss k.val≤
      prefixScore (Seg.env (Seg.subSegment (a u) (p u) (cut k.val) (cut (k.val+1))
        (hm (by omega)) (by change cut (k.val+1)≤n;rw [←hcutN];exact hm (by omega))) ω)
        b d (subPath (p u) (cut k.val) (cut (k.val+1)) (hm (by omega))
          (by change cut (k.val+1)≤n;rw [←hcutN];exact hm (by omega))) (cut (k.val+1)-cut k.val) := by
    apply Seg.exists_high_actual_slice (a u) (p u) (l^4) (Nat.pow_pos hl) cut hcut0 hcutN hm ω b d loss
    exact hscore (j u) (hj u)
  choose k hk using hs
  let a' (u : J) := Seg.subSegment (a u) (p u) (cut (k u).val) (cut ((k u).val+1))
    (hm (by omega)) (by change cut ((k u).val+1)≤n;rw [←hcutN];exact hm (by omega))
  let p' (u : J) := subPath (p u) (cut (k u).val) (cut ((k u).val+1))
    (hm (by omega)) (by change cut ((k u).val+1)≤n;rw [←hcutN];exact hm (by omega))
  have hpos (u : J) : Seg.startPos (a' u)=winningPosition (winnerParent Z ω b d) n (x+j u) (cut (k u).val) := by
    exact winnerPath_position Z ω b d n (x+j u) hn (by have := hj u;omega) _ (by rw [←hcutN];exact hm (k u).isLt.le)
  have hb (u : J) := hcorr (j u) (hj u) (k u).val (k u).isLt
  choose v hv using hb
  let f (u : J) := (k u,v u)
  let Bins : Finset (Fin (l^4) × Fin (Q*l^5)) := Finset.univ
  let P (u : Fin (l^4) × Fin (Q*l^5)) : Segment N→Prop :=
    ancestorBinPred (cut u.1.val) (cut (u.1.val+1)-cut u.1.val) (anchor u.1.val+u.2.val*w u.1.val) (w u.1.val)
  let H (u : Fin (l^4) × Fin (Q*l^5)) := -loss u.1.val
  have hS : l^10≤S.card := by
    simpa [S,J,Fintype.card_coe,origins,ancestorCount] using hcount
  have hB : Bins.card≤Q*l^9 := by
    simp [Bins,Fintype.card_prod]
    calc
      l^4*(Q*l^5)=Q*(l^4*l^5) := by ring
      _=Q*l^9 := by rw [←pow_add]
      _≤Q*l^9 := le_rfl
  have hne : Bins.Nonempty := by
    refine ⟨(⟨0,Nat.pow_pos hl⟩,⟨0,Nat.mul_pos hQ (Nat.pow_pos hl)⟩),Finset.mem_univ _⟩
  have hP (u : J) (_ : u∈S) : P (f u) (a' u) := by
    refine ⟨?_,rfl,?_⟩
    · change 0+cut (k u).val=cut (k u).val
      omega
    · rw [show Seg.startPos (a' u)=_ from hpos u]
      change anchor (k u).val+(v u).val*w (k u).val≤_ ∧ _ <
        anchor (k u).val+(v u).val*w (k u).val+w (k u).val
      exact ⟨(hv u).1,by have hh := (hv u).2;rw [Nat.add_mul] at hh;omega⟩
  have hd (u : J) (_ : u∈S) (v : J) (_ : v∈S) (huv : u≠v) :
      Disjoint (Seg.pathArrivalSites (a' u) (p' u)) (Seg.pathArrivalSites (a' v) (p' v)) := by
    have he : winnerOrigin Z ω b d n (x+j u)≠winnerOrigin Z ω b d n (x+j v) := by
      rw [hj' u,hj' v]
      exact fun h=>huv (Subtype.ext h)
    have H := distinct_winner_arrivals Z ω b d n (x+j u) (x+j v) hn
      (by have := hj u;omega) (by have := hj v;omega) he
    exact H.mono (Seg.subSegment_arrivals_subset ..) (Seg.subSegment_arrivals_subset ..)
  exact ancestor_bin_disjoint_witness S Bins f (fun _ _=>Finset.mem_univ _) l Q hl hQ hne hS hB a' p' P b d H ω hP
    (fun u _=>hk u) hd

#print axioms ancestor_count_implies_bins
end KpzJumpAudit.FiniteLPP
