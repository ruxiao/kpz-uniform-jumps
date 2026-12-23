import JumpJointPackingTransfer

set_option maxHeartbeats 1000000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- A joint packing bound for path families selected using all weights.
The only finite-array probability input is the one-bin loss estimate. -/
theorem jointPackingCount_tail {N n u₀ : ℕ}
    (F : Finset (SlabPath N n u₀)) (E₀ : SlabPath N n u₀→Set Environment)
    (b d v : ℝ) (hv : 0≤v ∧ v≤1) (i l L Q T₀ : ℕ)
    (hn : 0<n) (hl : 0<l) (hQ : 0<Q) (hT : 1≤T₀)
    (hln : (2*L+3)*T₀<l)
    (W : ℕ→ℕ) (A : ℕ→ℝ) (D E C : ℝ) (hD:0<D) (hE:0<E) (hC:0≤C)
    (hA:∀ t,0<A t) (hW:∀ t,0<W t) (hWn : W n≤n+1)
    (HR : ∀ h T : ℕ,0<h→h≤T→(W T:ℝ)≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (hlarge : 2*E*C ≤ l) (hi : (L*l)*W n ≤ i)
    (cover : ∀ w : ℕ,0<w→(W n:ℝ)≤2*D*(l:ℝ)^4*w→(2*(L*l)+1)*W n+2≤(Q*l^5)*w)
    (δ ε : ℝ) (hδ : 0≤δ) (bad : Set Environment)
    (hbad : (LPP.iid LPP.uniformWeights).real bad≤ε)
    (hprob : T₀*l^4≤n → ∀ (k : Fin (l^4)) (j : Fin (Q*l^5)),
      let cut := balancedCut n (l^4)
      let m := cut (k.val+1)-cut k.val
      let x := lossAnchor i (W n) (L*l) v (u₀+cut k.val)+j.val*W m
      (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real
        (segEvent N (middleWindowPred (u₀+cut k.val) m x (W m) false) b d (-A m))≤δ)
    (Hgood : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ω ∉ bad → ∀ j ∈ F, ω ∈ E₀ j →
      actualRect N ω ∈ rectAdmissible b d v (-C*l*A n)
        ((i:ℝ)-(L*l)*W n) ((i:ℝ)+((L*l:ℕ)+1)*W n) j) :
    (LPP.iid LPP.uniformWeights).real {ω | l^10 ≤ jointPackingCount F E₀ ω} ≤
      ε + (Q:ℝ)*(l:ℝ)^9*δ^(l/Q) := by
  let G : SlabPath N n u₀ → Set (Site N → ℝᵒᵈ) :=
    rectAdmissible b d v (-C*l*A n) ((i:ℝ)-(L*l)*W n) ((i:ℝ)+((L*l:ℕ)+1)*W n)
  have hm : ∀ j, MeasurableSet (G j) := fun j => rectAdmissible_measurable _ _ _ _ _ _ j
  have ht := jointPackingCount_transfer F E₀ G hm (l^10) (Nat.pow_pos hl) bad Hgood
  have hp := slabPackingCount_tail F G b d v hv i l L Q T₀ hn hl hQ hT hln
    W A D E C hD hE hC hA hW hWn HR hlarge hi cover δ 0 hδ ∅ (le_of_eq (measureReal_empty (μ := Measure.infinitePi (fun _ : Site N => LPP.uniformWeights)))) hprob
    (fun _ _ _ _ h => h)
  rw [zero_add] at hp
  exact ht.trans (add_le_add hbad hp)

#print axioms jointPackingCount_tail
end KpzJumpAudit.FiniteLPP

