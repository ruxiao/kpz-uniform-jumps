import JumpMiddleHarris
import JumpMiddleIntervals

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def middleRectPred {N : ℕ} (u m i j Wi Wj : ℕ) (a : Segment N) : Prop :=
  Seg.startTime a=u ∧ Seg.len a=m ∧ i ≤ Seg.startPos a ∧ Seg.startPos a < i+Wi ∧
    j ≤ Seg.endPos a ∧ Seg.endPos a < j+Wj

theorem nat_block_cover (x i W q : ℕ) (hW : 0 < W) (hi : i ≤ x)
    (hx : x < i+q*W) : ∃ k : Fin q, i+k.val*W ≤ x ∧ x < i+k.val*W+W := by
  have hdiv : (x-i)/W < q := (Nat.div_lt_iff_lt_mul hW).2 (by omega)
  refine ⟨⟨(x-i)/W,hdiv⟩,?_,?_⟩
  · change i+((x-i)/W)*W ≤ x
    have h := Nat.div_mul_le_self (x-i) W
    omega
  · change x < i+((x-i)/W)*W+W
    have h := Nat.mod_lt (x-i) hW
    have h' := Nat.mod_add_div (x-i) W
    rw [Nat.mul_comm W] at h'
    omega

/-- Cover fixed rectangles of sizes at most q₁ W_u and q₂ W_u
by q₁q₂ middle blocks. Their loss events are positively associated;
there is no independence assumption among paths. -/
theorem middle_rect_loss (N u m i j q₁ q₂ : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K A p ε : ℝ) (hK : 1 ≤ K) (hA : 0 < A) (he : 0 ≤ ε) (hpε : 0 ≤ p-ε)
    (hi : u ≤ i) (ht : u+m+u ≤ N)
    (hpad1 : i+q₁*timeWidth u μ b d K+(u+m+u) ≤ N)
    (hpad2 : j+q₂*timeWidth u μ b d K+(u+m+u) ≤ N)
    (hfree : freeMean u μ b d ≤ 0)
    (hε : 2*(K+1)*timeScale u μ b d ≤ ε*(A/8))
    (hp : ∀ y : Fin (u+m+u+1),
      p ≤ (Measure.infinitePi (fun _ : Site (u+m+u) => μ)).real {ω | endpointScore y ω b d < -A/4}) :
    let W := timeWidth u μ b d K
    (p-ε)^(q₁*q₂) ≤ (Measure.infinitePi (fun _ : Site N => μ)).real
      (segEvent N (middleRectPred u m i j (q₁*W) (q₂*W)) b d (-A/8))ᶜ := by
  dsimp only
  let W := timeWidth u μ b d K
  let P := Measure.infinitePi (fun _ : Site N => μ)
  let J := Fin q₁ × Fin q₂
  let Q (k : J) := middleRectPred (N:=N) u m (i+k.1.val*W) (j+k.2.val*W) W W
  let E := fun k => (segEvent N (Q k) b d (-A/8))ᶜ
  change i+q₁*W+(u+m+u) ≤ N at hpad1
  change j+q₂*W+(u+m+u) ≤ N at hpad2
  have hW : 0 < W := timeWidth_pos u μ hμ b d K hK
  have hpE (k : J) : p-ε ≤ P.real (E k) := by
    have h1 : i+k.1.val*W+W+(u+m+u) ≤ N := by
      have H := Nat.mul_le_mul_right W (Nat.succ_le_of_lt k.1.isLt)
      rw [Nat.succ_mul] at H
      omega
    have h2 : j+k.2.val*W+W+(u+m+u) ≤ N := by
      have H := Nat.mul_le_mul_right W (Nat.succ_le_of_lt k.2.isLt)
      rw [Nat.succ_mul] at H
      omega
    have H := middle_interval_loss N u m (i+k.1.val*W) (j+k.2.val*W) μ hμ
      b d K A p ε hK hA he (by omega) ht h1 h2 hfree hε hp
    have heq : E k={ω | ∀ a : Segment N, Q k a → Seg.score a ω b d < -A/8} := by
      ext ω
      simp [E,segEvent,not_le]
    rw [heq]
    exact H
  have hprod : (p-ε)^(q₁*q₂) ≤ ∏ k : J,P.real (E k) := by
    have H := Finset.prod_le_prod₀ (s := (Finset.univ : Finset J))
      (fun k _ => hpε) (fun k _ => hpE k)
    simpa [J] using H
  have hH := common_loss_harris (Finset.univ : Finset J) μ Q b d (-A/8)
  have hsub : (⋂ k∈(Finset.univ : Finset J),E k)⊆
      (segEvent N (middleRectPred u m i j (q₁*W) (q₂*W)) b d (-A/8))ᶜ := by
    intro ω hω
    intro hw
    obtain ⟨a,ha,hs⟩ := hw
    obtain ⟨ht',hm,hxi,hxj,hyi,hyj⟩ := ha
    obtain ⟨k,hk⟩ := nat_block_cover (Seg.startPos a) i W q₁ hW hxi hxj
    obtain ⟨l,hl⟩ := nat_block_cover (Seg.endPos a) j W q₂ hW hyi hyj
    have hbad : ω∈segEvent N (Q (k,l)) b d (-A/8) :=
      ⟨a,⟨ht',hm,hk.1,hk.2,hl.1,hl.2⟩,hs⟩
    exact (mem_iInter.mp (mem_iInter.mp hω (k,l)) (Finset.mem_univ _)) hbad
  exact hprod.trans (hH.trans (measureReal_mono (μ:=P) hsub))

#print axioms middle_rect_loss
end KpzJumpAudit.FiniteLPP
