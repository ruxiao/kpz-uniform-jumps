import JumpActualTraceScore
import JumpAncestorActualSlice
import JumpPackingActualCount
import JumpCommonRowsMeeting
import JumpBirthTruncation
import JumpTwoPackingPathGeometry

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Agreement on the entire closed interval, including its left endpoint.
The arrival certificate uses only positions strictly after that endpoint. -/
def slabMatches {N n u : ℕ} (z : SlabPath N n u) (p : ℕ → ℤ) : Prop :=
  ∀ t ≤ n, (Seg.globalPos z.val.1 z.val.2 t : ℤ) = p (u+t)

theorem slabMatches_disjoint {N n u : ℕ} {z w : SlabPath N n u} {p q : ℕ → ℤ}
    (hz : slabMatches z p) (hw : slabMatches w q) (hd : slabDisjoint p q u (u+n)) :
    slabPathDisjoint z w := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp ha
  obtain ⟨v',hv',hev'⟩ := Finset.mem_image.mp hb
  obtain ⟨t,_,ht,rfl⟩ := segment_visitor z.val.2 0 (Seg.len z.val.1) v hv
  obtain ⟨s,_,hs,rfl⟩ := segment_visitor w.val.2 0 (Seg.len w.val.1) v' hv'
  have he := hev.trans hev'.symm
  have htime := congrArg (fun v : Site N => v.1.val) he
  change Seg.startTime z.val.1 + min t (Seg.len z.val.1) =
    Seg.startTime w.val.1 + min s (Seg.len w.val.1) at htime
  rw [min_eq_left ht, min_eq_left hs, z.property.2, w.property.2] at htime
  have hts : t = s := Nat.add_left_cancel htime
  subst s
  rw [z.property.1] at ht
  have hpos := congrArg (fun v : Site N => v.2.val) he
  change Seg.globalPos z.val.1 z.val.2 t = Seg.globalPos w.val.1 w.val.2 t at hpos
  exact hd (u+t) (by omega) (by omega)
    ((hz t ht).symm.trans ((congrArg Nat.cast hpos).trans (hw t ht)))

/-- Realize a restriction of the unbounded trace by a genuine path in
the original finite rectangle, with no change of its weights. -/
theorem forwardTrace_slab_exists (N u n T x : ℕ) (hu : u+n≤T) (hx : T≤x)
    (hxN : x+T≤N) (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t, F t = update (fun i => ω (-(LPP.site i t))) (F (t-1))) :
    ∃ z : SlabPath N n u, slabMatches z (forwardTrace F T x) := by
  let Z := actualWindowInput F 0 0
  let a := winnerSegment Z (actualRect N ω) 0 0 T x (by omega) hxN
  let r := winnerPath Z (actualRect N ω) 0 0 T x (by omega) hxN
  let z : SlabPath N n u :=
    ⟨⟨Seg.subSegment a r u (u+n) (by omega) hu, subPath r u (u+n) (by omega) hu⟩,
      show u+n-u=n by omega, show 0+u=u by omega⟩
  refine ⟨z, ?_⟩
  intro t ht
  have H := congrArg (fun w : Site T => w.2.val)
    (subPath_vertex r u (u+n) (by omega) hu t (by omega))
  change (vertex r u).2.val + (vertex (subPath r u (u+n) (by omega) hu) t).2.val =
    (vertex r (u+t)).2.val at H
  refine Eq.trans ?_ (actual_window_path_position N ω F hF 0 0 0 T x (by omega) hx hxN
    (u+t) (by omega))
  apply congrArg Nat.cast
  change Seg.startPos a + (vertex r u).2.val +
    (vertex (subPath r u (u+n) (by omega) hu) t).2.val =
    Seg.startPos a + (vertex r (u+t)).2.val
  rw [Nat.add_assoc, H]

theorem forwardTrace_recut (F : ℤ → Row) (T : ℕ) (x : ℤ) (u n : ℕ) (hu : u+n ≤ T)
    (t : ℕ) (ht : t ≤ n) :
    backTrace F (n-t) (↑(u+n : ℕ)) (forwardTrace F T x (u+n)) =
      forwardTrace F T x (u+t) := by
  have H := backTrace_add F (T-(u+n)) (n-t) T x
  rw [show T-(u+n)+(n-t)=T-(u+t) by omega,
      show (T:ℤ)-((T-(u+n):ℕ):ℤ)=↑(u+n:ℕ) by omega] at H
  exact H.symm

theorem slabMatches_weight {N n u : ℕ} {z : SlabPath N n u} {p : ℕ→ℤ}
    (hz : slabMatches z p) (ω : Environment) (t : ℕ) (ht : t≤n) :
    OrderDual.ofDual (Seg.env z.val.1 (actualRect N ω) (vertex z.val.2 t)) =
      ω (-(LPP.site (p (u+t)) (↑(u+t:ℕ)))) := by
  change ω (-(Seg.globalPos z.val.1 z.val.2 t : ℤ),
    (Seg.globalPos z.val.1 z.val.2 t : ℤ) -
      ↑(Seg.startTime z.val.1 + min t (Seg.len z.val.1))) = _
  rw [hz t ht, z.property.1, z.property.2, min_eq_left ht]
  congr 1
  ext <;> simp [LPP.site]

/-- Both scores exclude the bottom site. Reversing the finite sum thus
preserves the two endpoint conventions exactly. -/
theorem slabMatches_score {N n u T : ℕ} (hu : u+n≤T) (ω : Environment) (F : ℤ→Row)
    (x : ℤ) (b d : ℝ) (z : SlabPath N n u) (hz : slabMatches z (forwardTrace F T x)) :
    prefixScore (Seg.env z.val.1 (actualRect N ω)) b d z.val.2 (Seg.len z.val.1) =
      actualTraceScore ω F b d n (↑(u+n:ℕ)) (forwardTrace F T x (u+n)) := by
  let p := forwardTrace F T x
  let r := z.val.2
  have hlen := z.property.1
  have hsum :
      (∑ j ∈ Finset.range n, OrderDual.ofDual (Seg.env z.val.1 (actualRect N ω)
        (vertex r (j+1)))) =
      ∑ j ∈ Finset.range n, ω (-(LPP.site (backTrace F j (↑(u+n:ℕ)) (p (u+n)))
        (↑(u+n:ℕ)-(j:ℤ)))) := by
    rw [← Finset.sum_range_reflect (fun j =>
      ω (-(LPP.site (backTrace F j (↑(u+n:ℕ)) (p (u+n))) (↑(u+n:ℕ)-(j:ℤ))))) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [slabMatches_weight hz ω (j+1) (by omega)]
    have he := forwardTrace_recut F T x u n hu (j+1) (by omega)
    rw [show n-(j+1) = n-1-j by omega] at he
    dsimp only [p]
    rw [he,show (↑(u+n:ℕ):ℤ)-↑(n-1-j:ℕ)=↑(u+(j+1):ℕ) by omega]
  have hd :
      ((vertex r n).2.val:ℝ) =
      (p (u+n):ℝ) - (backTrace F n (↑(u+n:ℕ)) (p (u+n)):ℝ) := by
    have h₀ := hz 0 (by omega)
    have h₁ := hz n le_rfl
    unfold Seg.globalPos at h₀ h₁
    rw [vertex_start_x, Nat.add_zero] at h₀
    have he := forwardTrace_recut F T x u n hu 0 (by omega)
    rw [Nat.sub_zero] at he
    dsimp only [p,r]
    rw [he]
    have HI : ((vertex z.val.2 n).2.val:ℤ) = forwardTrace F T x (u+n) -
        forwardTrace F T x (u+0) := by omega
    exact_mod_cast HI
  change prefixScore (Seg.env z.val.1 (actualRect N ω)) b d r (Seg.len z.val.1) = _
  refine Eq.trans (congrArg (prefixScore (Seg.env z.val.1 (actualRect N ω)) b d r) hlen) ?_
  rw [prefix_plane _ _ _ _ n hlen.ge, hsum, hd]
  rfl

#print axioms slabMatches_disjoint
#print axioms forwardTrace_slab_exists
#print axioms forwardTrace_recut
#print axioms slabMatches_score
end KpzJumpAudit.FiniteLPP
