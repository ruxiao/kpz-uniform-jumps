import JumpAncestorOriginLaw
import JumpAncestorIntegerExpectation
import JumpAncestorSurvivalLower
import JumpAncestorWindowProb
import JumpAncestorMeasurableActual

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- Under a true good-window event probability at least p, confinement
of the actual winner implies p ≤ (2L+1)W R_n for the unrestricted
iid ancestry law.  No independence between different origins. -/
theorem survival_lower_from_window {N n i : ℕ} (hn : 0<n) (hnN : n≤N)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ)
    (ν : ProbabilityMeasure State) (hν : RecoveringLaw (iidLaw μ) ν)
    (b d K κ z p : ℝ) (hκ : 0<κ)
    (hpad : i+preferredPos n (μ:Measure ℝᵒᵈ) b d+timeWidth n (μ:Measure ℝᵒᵈ) b d K+n≤N)
    (hi : n ≤ i) (hW : 0<timeWidth n (μ:Measure ℝᵒᵈ) b d K)
    (L : ℕ) (hL : 2*(8+κ+2)*z/κ+1/2≤L)
    (hgood : p≤((ν:Measure State).prod ρ).real {s | ancestorWindowBound hnN (μ:Measure ℝᵒᵈ) b d K κ z hpad
      (fromStationary N s.1) (fun y=>s.2 y-s.2 i)}) :
    p≤((2*(L:ℝ)+1)*(timeWidth n (μ:Measure ℝᵒᵈ) b d K:ℝ))*iidSurvivalRate μ ρ b d n := by
  let W := timeWidth n (μ:Measure ℝᵒᵈ) b d K
  let c := preferredPos n (μ:Measure ℝᵒᵈ) b d
  let x := i+c
  let v := (c:ℝ)/n
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let Q := (ν:Measure State).prod ρ
  let good := {s : State×AncInput | ancestorWindowBound hnN (μ:Measure ℝᵒᵈ) b d K κ z hpad
      (fromStationary N s.1) (fun y=>s.2 y-s.2 i)}
  let Y := Finset.Icc ((i:ℤ)-(L:ℤ)*W) ((i:ℤ)+(L:ℤ)*W)
  let F := {s : State×AncInput | (winnerOrigin (fun y=>s.2 y-s.2 i) (fromStationary N s.1) b d n x:ℤ)∈Y}
  have hsub : good⊆F := by
    intro s hs
    have h := hs x le_rfl (by unfold x;omega)
    have H := h.1 0 n (Nat.zero_le _) le_rfl
    rw [winnerMoving_eq _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _),
      winnerMoving_eq _ _ _ _ _ _ _ _ _ _ le_rfl,winningPosition_end] at H
    have hvn : v*n=c := by unfold v;field_simp
    change |(winnerOrigin (fun y=>s.2 y-s.2 i) (fromStationary N s.1) b d n x:ℝ)-v*0-
        ((x:ℝ)-v*n)|≤(2*(8+κ+2)*z/κ+1/2)*W at H
    rw [mul_zero,sub_zero,hvn] at H
    have H' := abs_le.mp (H.trans (mul_le_mul_of_nonneg_right hL (by positivity : 0≤(W:ℝ))))
    change (winnerOrigin (fun y=>s.2 y-s.2 i) (fromStationary N s.1) b d n x:ℤ)∈Y
    unfold Y
    apply Finset.mem_Icc.mpr
    unfold x at H'
    push_cast at H'
    constructor
    · exact_mod_cast (show (i:ℝ)-(L:ℝ)*W≤(winnerOrigin (fun y=>s.2 y-s.2 i) (fromStationary N s.1) b d n x:ℝ) by linarith only [H'.1,H'.2])
    · exact_mod_cast (show (winnerOrigin (fun y=>s.2 y-s.2 i) (fromStationary N s.1) b d n x:ℝ)≤(i:ℝ)+(L:ℝ)*W by linarith only [H'.1,H'.2])
  have hp : p≤Q.real F := hgood.trans (measureReal_mono (μ:=Q) hsub)
  have hLaw := ancestorOrigin_recovering_law N n x i b d μ ρ ν hν (by omega) (by omega) Y
  change Q.real F=P.real {s | stateAncestor b d n s x∈Y} at hLaw
  rw [hLaw] at hp
  have hR := ancestor_survival_lower P (stateAncestor b d n) Y
    {s | stateAncestor b d n s x∈Y} x p (iidSurvivalRate μ ρ b d n) hp
    (fun s hs=>hs) (iid_ancestor_survival_shift μ ρ hρ b d n)
  have hcard : (Y.card:ℝ)≤(2*(L:ℝ)+1)*W := by
    unfold Y
    rw [Int.card_Icc]
    have h : (i:ℤ)+L*W+1-((i:ℤ)-L*W)=2*(L:ℤ)*W+1 := by ring
    rw [h]
    have hpos : (0:ℤ)≤2*(L:ℤ)*W+1 := by positivity
    have hc : (((2*(L:ℤ)*W+1).toNat:ℕ):ℤ)=2*(L:ℤ)*W+1 := Int.toNat_of_nonneg hpos
    have hc' : (((2*(L:ℤ)*W+1).toNat:ℕ):ℝ)=2*(L:ℝ)*W+1 := by exact_mod_cast hc
    rw [hc']
    have hW' : (1:ℝ)≤W := by exact_mod_cast hW
    nlinarith only [hW']
  exact hR.trans (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)

#print axioms survival_lower_from_window
end KpzJumpAudit.FiniteLPP
