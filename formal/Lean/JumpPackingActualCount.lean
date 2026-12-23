import JumpPackingMeasurableMax
import JumpPackingFiniteTail

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Actual finite paths having a common time restriction. -/
abbrev SlabPath (N n u : ℕ) :=
  {q : (Σ a : Segment N,Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) //
    Seg.len q.1=n ∧ Seg.startTime q.1=u}

def slabPathDisjoint {N n u : ℕ} (x y : SlabPath N n u) : Prop :=
  Disjoint (Seg.pathArrivalSites x.val.1 x.val.2) (Seg.pathArrivalSites y.val.1 y.val.2)

/-- A genuinely measurable maximum number of disjoint eligible
actual paths in a finite rectangle. The eligibility events may be
arbitrarily dependent and may be selected using the entire slab. -/
def slabPackingCount {N n u : ℕ} (F : Finset (SlabPath N n u))
    (E : SlabPath N n u→Set (Site N→ℝᵒᵈ)) : (Site N→ℝᵒᵈ)→ℕ :=
  packingMax F E slabPathDisjoint

theorem slabPackingCount_measurable {N n u : ℕ} (F : Finset (SlabPath N n u))
    (E : SlabPath N n u→Set (Site N→ℝᵒᵈ)) (hE : ∀ j,MeasurableSet (E j)) :
    Measurable (slabPackingCount F E) := packingMax_measurable F E hE slabPathDisjoint

theorem slabPackingCount_le {N n u : ℕ} (F : Finset (SlabPath N n u))
    (E : SlabPath N n u→Set (Site N→ℝᵒᵈ)) (ω : Site N→ℝᵒᵈ) :
    slabPackingCount F E ω≤F.card := packingMax_le F E slabPathDisjoint ω

/-- The actual finite count tail, with no assumption that eligible
paths are independently sampled, and no measurability assumption
on the choice of a maximizing witness. -/
theorem slabPackingCount_tail {N n u₀ : ℕ}
    (F : Finset (SlabPath N n u₀)) (E₀ : SlabPath N n u₀→Set (Site N→ℝᵒᵈ))
    (b d v : ℝ) (hv : 0≤v ∧ v≤1) (i l L Q T₀ : ℕ)
    (hn : 0<n) (hl : 0<l) (hQ : 0<Q) (hT : 1≤T₀)
    (hln : (2*L+3)*T₀<l)
    (W : ℕ→ℕ) (A : ℕ→ℝ) (D E C : ℝ) (hD:0<D) (hE:0<E) (hC:0≤C)
    (hA:∀ t,0<A t) (hW:∀ t,0<W t) (hWn : W n≤n+1)
    (HR : ∀ h T : ℕ,0<h→h≤T→(W T:ℝ)≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (hlarge : 2*E*C ≤ l) (hi : (L*l)*W n ≤ i)
    (cover : ∀ w : ℕ,0<w→(W n:ℝ)≤2*D*(l:ℝ)^4*w→(2*(L*l)+1)*W n+2≤(Q*l^5)*w)
    (δ ε : ℝ) (hδ : 0≤δ) (bad : Set (Site N→ℝᵒᵈ))
    (hbad : (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real bad≤ε)
    (hprob : T₀*l^4≤n → ∀ (k : Fin (l^4)) (j : Fin (Q*l^5)),
      let cut := balancedCut n (l^4)
      let m := cut (k.val+1)-cut k.val
      let x := lossAnchor i (W n) (L*l) v (u₀+cut k.val)+j.val*W m
      (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real
        (segEvent N (middleWindowPred (u₀+cut k.val) m x (W m) false) b d (-A m))≤δ)
    (Hgood : ∀ ω∉bad,∀ j∈F,ω∈E₀ j →
      -C*l*A n≤prefixScore (Seg.env j.val.1 ω) b d j.val.2 (Seg.len j.val.1) ∧
      ∀ t≤n,
        let x := (Seg.startPos j.val.1+(vertex j.val.2 t).2.val:ℕ)
        (i:ℝ)-(L*l)*W n≤(x:ℝ)-v*((u₀:ℝ)+t) ∧
          (x:ℝ)-v*((u₀:ℝ)+t)≤(i:ℝ)+((L*l:ℕ)+1)*W n) :
    (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real
      {ω | l^10≤slabPackingCount F E₀ ω}≤ε+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q) := by
  apply finite_packing_tail (J:=SlabPath N n u₀) b d v hv n u₀ i l L Q T₀ hn hl hQ hT hln W A D E C hD hE hC hA hW hWn HR hlarge hi cover δ ε hδ bad _ hbad hprob
  intro ω hω hb
  change l^10≤packingMax F E₀ slabPathDisjoint ω at hω
  obtain ⟨S,hS,hcount,hEv⟩ := (packingMax_threshold F E₀ slabPathDisjoint ω (l^10) (Nat.pow_pos hl)).mp hω
  refine ⟨S,(fun j=>j.val.1),(fun j=>j.val.2),(fun j=>j.property.1),(fun j=>j.property.2),hcount,?_,?_,?_⟩
  · intro j hj
    exact (Hgood ω hb j (hS hj) (hEv.1 j hj)).1
  · intro j hj
    exact (Hgood ω hb j (hS hj) (hEv.1 j hj)).2
  · exact hEv.2

#print axioms slabPackingCount_measurable
#print axioms slabPackingCount_le
#print axioms slabPackingCount_tail
end KpzJumpAudit.FiniteLPP
