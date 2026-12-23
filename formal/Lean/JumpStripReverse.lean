import JumpStripExponential

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Half-turn of the time strip, with all unused time coordinates
fixed, and full horizontal reflection. A permutation of the original
finite iid array. -/
def stripReflect (N T : ℕ) (hT : T≤N) (v : Site N) : Site N :=
  (flipX (⟨T,by omega⟩ : Fin (N+1)) v.1,v.2.rev)

theorem stripReflect_involutive (N T : ℕ) (hT : T≤N) :
    Function.Involutive (stripReflect N T hT) := fun v =>
  Prod.ext (flipX_involutive _ v.1) (Fin.rev_involutive v.2)

theorem stripReflect_law (N T : ℕ) (hT : T≤N) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Site N → ℝᵒᵈ => fun v=>x (stripReflect N T hT v))
      (Measure.infinitePi (fun _ : Site N => μ)) (Measure.infinitePi (fun _ : Site N => μ)) :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _,Measure.map_infinitePi_infinitePi_of_inj
    (stripReflect_involutive N T hT).injective⟩

def Seg.reverse {N : ℕ} (T : ℕ) (a : Segment N) (hT : T≤N)
    (ha : Seg.endTime a≤T) (hx : Seg.len a≤Seg.endPos a) : Segment N :=
  Seg.make N (T-Seg.endTime a) (N-Seg.endPos a) (Seg.len a) (Seg.disp a)
    (by have := Seg.timeBound a;unfold Seg.endTime at *;omega)
    (by have := Seg.spaceBound a;have := Seg.dispBound a;unfold Seg.endPos at *;omega)
    (Seg.dispBound a)

theorem Seg.reverse_arrival_vertex {N : ℕ} (T : ℕ) (a : Segment N) (hT : T≤N)
    (ha : Seg.endTime a≤T) (hx : Seg.len a≤Seg.endPos a)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) (j : ℕ) (hj : j≤Seg.len a) :
    stripReflect N T hT (translateSite N (Seg.startTime (Seg.reverse T a hT ha hx))
      (Seg.startPos (Seg.reverse T a hT ha hx)) (Seg.len a) (Seg.timeBound _) (Seg.spaceBound _)
        (vertex (reversePath p) j)) =
      translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a) (Seg.timeBound a) (Seg.spaceBound a)
        (vertex p (Seg.len a-j)) := by
  have hlen : Seg.len (Seg.reverse T a hT ha hx)=Seg.len a := rfl
  have hjtime : (vertex (reversePath p) j).1.val=j := layer_vertex _ _ hj
  have hrx : (vertex (reversePath p) j).2.val=Seg.disp a-(vertex p (Seg.len a-j)).2.val := by
    rw [reverse_vertex p j hj]
    exact flipX_val (path_le_endpoint p (time _ _))
  have hpx : (vertex p (Seg.len a-j)).2.val≤Seg.disp a := path_le_endpoint p _
  have htime : ((translateSite N (Seg.startTime (Seg.reverse T a hT ha hx))
    (Seg.startPos (Seg.reverse T a hT ha hx)) (Seg.len a) (Seg.timeBound _) (Seg.spaceBound _)
      (vertex (reversePath p) j)).1).val≤T := by
    change T-Seg.endTime a+(vertex (reversePath p) j).1.val≤T
    rw [hjtime]
    unfold Seg.endTime at *
    omega
  apply Prod.ext <;> apply Fin.ext
  · change (flipX (⟨T,by omega⟩ : Fin (N+1))
      ((translateSite N (Seg.startTime (Seg.reverse T a hT ha hx)) (Seg.startPos (Seg.reverse T a hT ha hx))
      (Seg.len a) (Seg.timeBound _) (Seg.spaceBound _) (vertex (reversePath p) j)).1)).val=_
    rw [flipX_val htime]
    change T-(T-Seg.endTime a+(vertex (reversePath p) j).1.val)=Seg.startTime a+(vertex p (Seg.len a-j)).1.val
    rw [hjtime,show (vertex p (Seg.len a-j)).1.val=Seg.len a-j from layer_vertex p _ (Nat.sub_le _ _)]
    unfold Seg.endTime at *
    omega
  · change ((translateSite N (Seg.startTime (Seg.reverse T a hT ha hx)) (Seg.startPos (Seg.reverse T a hT ha hx))
      (Seg.len a) (Seg.timeBound _) (Seg.spaceBound _) (vertex (reversePath p) j)).2.rev).val=_
    rw [Fin.val_rev]
    change N+1-(N-Seg.endPos a+(vertex (reversePath p) j).2.val+1)=Seg.startPos a+(vertex p (Seg.len a-j)).2.val
    rw [hrx]
    have h := Seg.spaceBound a
    have h' := Seg.dispBound a
    unfold Seg.endPos at *
    omega

/-- Reversal transforms the realized path's arrivals into departures.
The difference is exactly the two endpoint weights, even for a
segment selected from the entire array. -/
theorem Seg.reverse_score {N : ℕ} (T : ℕ) (a : Segment N) (hT : T≤N)
    (ha : Seg.endTime a≤T) (hx : Seg.len a≤Seg.endPos a)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (ω : Site N → ℝᵒᵈ) (b d : ℝ) :
    let a' := Seg.reverse T a hT ha hx
    let ω' (v : Site N) := ω (stripReflect N T hT v)
    prefixScore (Seg.env a ω) b d p (Seg.len a) =
      prefixScore (Seg.env a' ω') b d (reversePath p) (Seg.len a) +
      OrderDual.ofDual (Seg.env a ω (vertex p (Seg.len a)))-OrderDual.ofDual (Seg.env a ω (vertex p 0)) := by
  let a' := Seg.reverse T a hT ha hx
  let ω' (v : Site N) := ω (stripReflect N T hT v)
  have h0 := suffix_reverse_score p (Seg.env a ω) b d 0 (Nat.zero_le _)
  rw [prefix_zero,Nat.sub_zero,sub_zero] at h0
  have he : prefixScore (fun w => Seg.env a ω (reflectSite ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ w))
      b d (reversePath p) (Seg.len a) = prefixScore (Seg.env a' ω') b d (reversePath p) (Seg.len a) := by
    have hright : prefixScore (Seg.env a' ω') b d (reversePath p) (Seg.len a) =
      (∑ j∈Finset.range (Seg.len a), OrderDual.ofDual (Seg.env a' ω' (vertex (reversePath p) (j+1)))) -
        b*(Seg.len a:ℝ)-d*(vertex (reversePath p) (Seg.len a)).2.val :=
      @prefix_plane (Seg.len a) _ (Seg.env a' ω') b d (reversePath p) (Seg.len a) le_rfl
    rw [prefix_plane _ b d (reversePath p) _ le_rfl,hright]
    have hh : (∑ j∈Finset.range (Seg.len a),OrderDual.ofDual (Seg.env a ω (reflectSite ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩
        (vertex (reversePath p) (j+1))))) =
      ∑ j∈Finset.range (Seg.len a),OrderDual.ofDual (Seg.env a' ω' (vertex (reversePath p) (j+1))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hv : reflectSite (⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ : Fin (Seg.len a+1))
        (vertex (reversePath p) (j+1))=vertex p (Seg.len a-(j+1)) := by
        rw [reverse_vertex p _ (by omega),reflect_involutive]
      rw [hv]
      unfold Seg.env ω'
      exact congrArg (fun v : Site N => OrderDual.ofDual (ω v)) (Seg.reverse_arrival_vertex T a hT ha hx p (j+1) (by omega)).symm
    rw [hh]
  rw [he] at h0
  exact h0

theorem Seg.reverse_moving {N : ℕ} (T : ℕ) (a : Segment N) (hT : T≤N)
    (ha : Seg.endTime a≤T) (hx : Seg.len a≤Seg.endPos a)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (v : ℝ) (j : ℕ) (hj : j≤Seg.len a) :
    Seg.pathMoving (Seg.reverse T a hT ha hx) (reversePath p) v j =
      (N:ℝ)-v*T-Seg.pathMoving a p v (Seg.len a-j) := by
  have hrx : (vertex (reversePath p) j).2.val=Seg.disp a-(vertex p (Seg.len a-j)).2.val := by
    rw [reverse_vertex p j hj]
    exact flipX_val (path_le_endpoint p (time _ _))
  have hpx : (vertex p (Seg.len a-j)).2.val≤Seg.disp a := path_le_endpoint p _
  have he : Seg.endPos a≤N := by have := Seg.spaceBound a;have := Seg.dispBound a;unfold Seg.endPos;omega
  unfold Seg.pathMoving
  change ((N-Seg.endPos a:ℕ):ℝ)+(vertex (reversePath p) j).2.val-v*(((T-Seg.endTime a:ℕ):ℝ)+j)=_
  rw [hrx,Nat.cast_sub he,Nat.cast_sub hpx,Nat.cast_sub ha,Nat.cast_sub hj]
  unfold Seg.endPos Seg.endTime
  push_cast
  ring

#print axioms Seg.reverse_score
#print axioms Seg.reverse_moving
end KpzJumpAudit.FiniteLPP
