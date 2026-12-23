import JumpOuterSlabTail
import JumpVisitorOuterTranslate

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Select a common rectangle for both the finite loss events and the
complete backward cone. Stationarity transfers the resulting estimate
to a window with left endpoint zero. -/
theorem visitorOuter_padded {ι : Type*} {Bm : ℝ} (slope : ι → ℝ)
    (f : ∀ j, UniformTilt Bm (slope j)) [Countable ι] {n u₀ : ℕ}
    (T Y : ℕ) (hu : u₀+n≤T)
    (b d v : ℝ) (hv : 0≤v ∧ v≤1) (l L Q T₀ : ℕ)
    (hn : 0<n) (hl : 0<l) (hQ : 0<Q) (hT : 1≤T₀)
    (hln : (2*L+3)*T₀<l)
    (W : ℕ→ℕ) (A : ℕ→ℝ) (D E C : ℝ) (hD:0<D) (hE:0<E) (hC:0≤C)
    (hA:∀ t,0<A t) (hW:∀ t,0<W t) (hWn : W n≤n+1)
    (HR : ∀ h T : ℕ,0<h→h≤T→(W T:ℝ)≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (hlarge : 2*E*C ≤ l)
    (cover : ∀ w : ℕ,0<w→(W n:ℝ)≤2*D*(l:ℝ)^4*w→(2*(L*l)+1)*W n+2≤(Q*l^5)*w)
    (δ ε : ℝ) (hδ : 0≤δ) (bad : ℕ → Set Environment)
    (hbad : ∀ i : ℕ, (LPP.iid LPP.uniformWeights).real (bad i)≤ε)
    (hloss : ∀ m ≥ T₀, ∃ M : ℕ, ∀ N u x : ℕ, M≤x → u+(2*M+W m+m)≤N → x+M+W m+m≤N →
      (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real
        (segEvent N (middleWindowPred u m x (W m) false) b d (-A m))≤δ)
    (Hgood : ∀ i : ℕ, ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ω ∉ bad i → ∀ (j : ι) (x : ℤ),
      let F := fun t => (f j).profile t ω
      let p := forwardTrace F T x
      traceVisits T v (i:ℝ) ((i:ℝ)+Y) p →
        -C*l*A n ≤ actualTraceScore ω F b d n (↑(u₀+n:ℕ)) (p (u₀+n)) ∧
        ∀ t ≤ n, (i:ℝ)-(L*l)*W n ≤ (p (u₀+t):ℝ) - v*((u₀:ℝ)+t) ∧
          (p (u₀+t):ℝ) - v*((u₀:ℝ)+t) ≤ (i:ℝ)+((L*l:ℕ)+1)*W n) :
    (LPP.iid LPP.uniformWeights).real {ω | l^10 ≤ visitorOuter slope f T u₀ (u₀+n) v 0 Y ω} ≤
      ε + (Q:ℝ)*(l:ℝ)^9*δ^(l/Q) := by
  let cut := balancedCut n (l^4)
  let m (k : Fin (l^4)) := cut (k.val+1)-cut k.val
  choose M HM using fun k : Fin (l^4) => hloss (max T₀ (m k)) (le_max_left _ _)
  let S := (Finset.univ : Finset (Fin (l^4))).sup fun k => M k+W (m k)+m k
  let i := (L*l)*W n+S+Y+3*T
  let N := i+u₀+n+2*S+(Q*l^5)*S+Y+3*T
  have hlo : (T:ℝ) ≤ i := by exact_mod_cast (show T ≤ i by unfold i; omega)
  have hhi : (i:ℝ)+Y+3*(T:ℝ) ≤ N := by
    exact_mod_cast (show i+Y+3*T≤N by unfold N; omega)
  have hi : (L*l)*W n ≤ i := by unfold i; omega
  refine (visitorOuter_translate slope f T u₀ (u₀+n) i (l^10) v Y hv (Nat.pow_pos hl)).trans ?_
  refine visitorOuter_tail slope f T i ((i:ℝ)+Y) hu hlo hhi b d v hv i l L Q T₀ hn hl hQ hT hln
    W A D E C hD hE hC hA hW hWn HR hlarge hi cover δ ε hδ (bad i) (hbad i) ?_ (Hgood i)
  intro hlen k j
  have hmk : T₀ ≤ m k :=
    ((Nat.le_div_iff_mul_le (Nat.pow_pos hl)).2 hlen).trans (balancedCut_slice n (l^4) k.val).1
  have hc : cut k.val ≤ n :=
    (balancedCut_mono n (l^4) k.isLt.le).trans_eq (balancedCut_last n (l^4) (Nat.pow_pos hl))
  have hs : M k+W (m k)+m k ≤ S :=
    Finset.le_sup (f:=fun q => M q+W (m q)+m q) (Finset.mem_univ k)
  have hbase : S ≤ i-(L*l)*W n := by unfold i; omega
  have hmar := loss_anchor_margin i (W n) (L*l) (u₀+cut k.val) v hv
  have hmul : j.val*W (m k) ≤ (Q*l^5)*S := Nat.mul_le_mul j.isLt.le (by omega)
  have H := HM k
  rw [max_eq_right hmk] at H
  apply H N (u₀+cut k.val) (lossAnchor i (W n) (L*l) v (u₀+cut k.val)+j.val*W (m k))
  · omega
  · unfold N; omega
  · unfold N; omega

#print axioms visitorOuter_padded
end KpzJumpAudit.FiniteLPP
