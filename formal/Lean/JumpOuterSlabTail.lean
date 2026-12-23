import JumpOuterSlab
import JumpJointPackingTail

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- A single estimate for the initial and final slabs in the same
infinite iid environment. All time parameters are absolute. -/
theorem visitorOuter_tail {ι : Type*} {Bm : ℝ} (slope : ι → ℝ)
    (f : ∀ j, UniformTilt Bm (slope j)) [Countable ι] {N n u₀ : ℕ}
    (T : ℕ) (lo hi' : ℝ) (hu : u₀+n≤T) (hlo : (T:ℝ)≤lo) (hhi : hi'+3*(T:ℝ)≤N)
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
    (Hgood : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ω ∉ bad → ∀ (j : ι) (x : ℤ),
      let F := fun t => (f j).profile t ω
      let p := forwardTrace F T x
      traceVisits T v lo hi' p →
        -C*l*A n ≤ actualTraceScore ω F b d n (↑(u₀+n:ℕ)) (p (u₀+n)) ∧
        ∀ t ≤ n, (i:ℝ)-(L*l)*W n ≤ (p (u₀+t):ℝ) - v*((u₀:ℝ)+t) ∧
          (p (u₀+t):ℝ) - v*((u₀:ℝ)+t) ≤ (i:ℝ)+((L*l:ℕ)+1)*W n) :
    (LPP.iid LPP.uniformWeights).real {ω | l^10 ≤ visitorOuter slope f T u₀ (u₀+n) v lo hi' ω} ≤
      ε + (Q:ℝ)*(l:ℝ)^9*δ^(l/Q) := by
  let F := (Finset.univ : Finset (SlabPath N n u₀))
  let E₀ := visitorSlab slope f T v lo hi' (N := N) (n := n) (u := u₀)
  have hcert := visitorSlab_good slope f (N := N) (n := n) (u := u₀) T v lo hi'
    b d (-C*l*A n) ((i:ℝ)-(L*l)*W n) ((i:ℝ)+((L*l:ℕ)+1)*W n) hu bad Hgood
  have sub : {ω | l^10 ≤ visitorOuter slope f T u₀ (u₀+n) v lo hi' ω} ≤ᵐ[LPP.iid LPP.uniformWeights]
      {ω | l^10 ≤ jointPackingCount F E₀ ω} := by
    filter_upwards [visitorOuter_le_joint slope f T v lo hi' hu hv hlo hhi] with ω h hω
    exact le_trans hω h
  refine (ENNReal.toReal_mono (measure_ne_top (LPP.iid LPP.uniformWeights) _)
    (measure_mono_ae sub)).trans ?_
  exact jointPackingCount_tail F E₀ b d v hv i l L Q T₀ hn hl hQ hT hln
    W A D E C hD hE hC hA hW hWn HR hlarge hi cover δ ε hδ bad hbad hprob hcert

#print axioms visitorOuter_tail
end KpzJumpAudit.FiniteLPP
