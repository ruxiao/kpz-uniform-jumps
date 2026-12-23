import JumpMiddleWindow

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Common loss on a true width-W_T window in either orientation.
The condition on the far-score tail is explicitly the verified strip
bound at scale T; no extra localization or independence is assumed. -/
theorem middle_padded_window_loss (N T u m i L q : ℕ)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K κ z p ε : ℝ) (hK : 1 ≤ K) (he : 0 ≤ ε) (hpε : 0 ≤ p-ε)
    (hκ : 0 ≤ κ) (hz : z+1/8 < κ*L)
    (ht : u+m+u ≤ T) (hTN : T ≤ N) (terminal : Bool)
    (hfree : freeMean u μ b d ≤ 0)
    (hε : 2*(K+1)*timeScale u μ b d ≤ ε*(timeScale T μ b d/8))
    (hcover : timeWidth T μ b d K ≤ q*timeWidth u μ b d K)
    (hpad : let v := (preferredPos T μ b d:ℝ)/T
      u+L*timeWidth T μ b d K+⌊v*m⌋₊+1 ≤ i)
    (hN : let v := (preferredPos T μ b d:ℝ)/T
      i+⌊v*m⌋₊+(2*L+3)*q*timeWidth u μ b d K+(u+m+u) ≤ N)
    (hp : ∀ y : Fin (u+m+u+1),
      p ≤ (Measure.infinitePi (fun _ : Site (u+m+u) => μ)).real
        {ω | endpointScore y ω b d < -timeScale T μ b d/4})
    (htail : let v := (preferredPos T μ b d:ℝ)/T
      let x0 := if terminal then (i:ℝ)-v*(u+m) else (i:ℝ)-v*u
      (Measure.infinitePi (fun _ : Site N => μ)).real
        (if terminal then normalizedTerminalStrip N T μ b d K κ x0 z
        else normalizedStartStrip N T μ b d K κ x0 z) ≤ 1/2) :
    (1/2:ℝ)*(p-ε)^(q*((2*L+3)*q)) ≤ (Measure.infinitePi (fun _ : Site N => μ)).real
      (segEvent N (middleWindowPred u m i (timeWidth T μ b d K) terminal)
        b d (-timeScale T μ b d/8))ᶜ := by
  let P := Measure.infinitePi (fun _ : Site N => μ)
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let w := timeWidth u μ b d K
  let A := timeScale T μ b d
  let c := ⌊v*m⌋₊
  let x0 := if terminal then (i:ℝ)-v*(u+m) else (i:ℝ)-v*u
  have hA : 0 < A := (by norm_num : (0:ℝ) < 1).trans_le (timeScale_ge_one T μ b d)
  have hW : 0 < W := timeWidth_pos T μ hμ b d K hK
  have hv : 0 ≤ v := by unfold v; positivity
  have hpad' : u+L*W+c+1 ≤ i := hpad
  have hN' : i+c+(2*L+3)*q*w+(u+m+u) ≤ N := hN
  have hcov : W ≤ q*w := hcover
  have hcov' : (2*L+3)*W ≤ ((2*L+3)*q)*w := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hcov
  have hlarge : q*w ≤ ((2*L+3)*q)*w := by
    have H := Nat.mul_le_mul_right (q*w) (show 1 ≤ 2*L+3 by omega)
    simpa [Nat.mul_assoc] using H
  have huN : u+m+u ≤ N := ht.trans hTN
  let F := farMiddlePred (N:=N) T u m v W x0 ((L:ℝ)*W) terminal
  have hFar : (1/2:ℝ) ≤ P.real (segEvent N F b d (-A/8))ᶜ := by
    have hWr : (0:ℝ) < W := by exact_mod_cast hW
    have hz' : z+1/8 < κ*((L:ℝ)*W)/W := by
      rw [show κ*((L:ℝ)*W)/W=κ*L by field_simp]
      exact hz
    have H := middle_far_subset N T u m μ b d K κ x0 ((L:ℝ)*W) z terminal hA hWr hκ hz'
    have HH := (measureReal_mono (μ:=P) H).trans htail
    change (1/2:ℝ) ≤ P.real (segEvent N F b d (-A/8))ᶜ
    rw [measureReal_compl (segEvent_measurable N F b d (-A/8)),probReal_univ]
    change P.real (segEvent N F b d (-A/8)) ≤ 1/2 at HH
    linarith only [HH]
  cases terminal
  · let j := i+c-L*W
    let R := middleRectPred (N:=N) u m i j (q*w) (((2*L+3)*q)*w)
    have hR : (p-ε)^(q*((2*L+3)*q)) ≤ P.real (segEvent N R b d (-A/8))ᶜ := by
      have hj : j ≤ i+c := by unfold j; omega
      exact middle_rect_loss N u m i j q ((2*L+3)*q) μ hμ b d K A p ε hK hA he hpε
        (by omega) huN (by change i+q*w+(u+m+u) ≤ N;omega) (by change j+((2*L+3)*q)*w+(u+m+u) ≤ N;omega) hfree hε hp
    have hC (a : Segment N) (ha : middleWindowPred u m i W false a) : R a ∨ F a := by
      have H := middle_window_far_cover T u m i W v L (by omega) hv hW false (by omega) a ha
      rcases H with H|H
      · left
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H
        exact ⟨h1,h2,h3,by omega,h5,by omega⟩
      · right; exact H
    rw [mul_comm]
    exact middle_window_loss_of_rect μ b d (-A/8) _ _ R F _ hC (pow_nonneg hpε _) (by norm_num) hR hFar
  · let j := i-c-L*W-1
    let R := middleRectPred (N:=N) u m j i (((2*L+3)*q)*w) (q*w)
    have hj : u ≤ j := by unfold j;omega
    have hR : (p-ε)^(q*((2*L+3)*q)) ≤ P.real (segEvent N R b d (-A/8))ᶜ := by
      rw [Nat.mul_comm q ((2*L+3)*q)]
      exact middle_rect_loss N u m j i ((2*L+3)*q) q μ hμ b d K A p ε hK hA he hpε
        hj huN (by change j+((2*L+3)*q)*w+(u+m+u) ≤ N;unfold j;omega) (by change i+q*w+(u+m+u) ≤ N;omega) hfree hε hp
    have hC (a : Segment N) (ha : middleWindowPred u m i W true a) : R a ∨ F a := by
      have H := middle_window_far_cover T u m i W v L (by omega) hv hW true (by omega) a ha
      rcases H with H|H
      · left
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H
        exact ⟨h1,h2,h3,by omega,h5,by omega⟩
      · right; exact H
    rw [mul_comm]
    exact middle_window_loss_of_rect μ b d (-A/8) _ _ R F _ hC (pow_nonneg hpε _) (by norm_num) hR hFar

#print axioms middle_padded_window_loss
end KpzJumpAudit.FiniteLPP
