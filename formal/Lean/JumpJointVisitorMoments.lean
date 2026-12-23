import JumpSplitVisitor
import JumpVisitorPadding
import JumpOuterSlabMoments
import JumpAncestorBins

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Both maxima are estimated on the original probability space. The
padding and translation are internal and K is independent of the tilts. -/
theorem joint_visitor_moments (p : ℕ) (D E R S γ C δ : ℝ) (T₀ : ℕ)
    (hD : 0 < D) (hE : 0 < E) (hR : 0 < R) (hS : 0 < S)
    (hγ : 0 < γ) (hC : 0 < C) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ), 0 < m → ∀ (b d v : ℝ), (0 ≤ v ∧ v ≤ 1) →
      ∀ (W : ℕ → ℕ) (A : ℕ → ℝ), (∀ t, 0 < A t) → (∀ t, 0 < W t) → W m ≤ m+1 →
      (∀ h T : ℕ,0<h→h≤T→(W T:ℝ)≤D*T/h*W h ∧ A T≤E*√((T:ℝ)/h)*A h) →
      (∀ n ≥ T₀, ∃ M : ℕ, ∀ N u x : ℕ, M≤x → u+(2*M+W n+n)≤N → x+M+W n+n≤N →
        (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real
          (segEvent N (middleWindowPred u n x (W n) false) b d (-A n))≤δ) →
      ∀ {ι : Type*} [Countable ι] {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j)),
      VisitTail slope f (3*m) b d v (W (3*m)) (A (3*m)) γ C R S →
      VisitTail slope f m b d v (W m) (A m) γ C R S →
      (∫ ω, (visitorMiddle slope f (3*m) m (2*m) v 0 (W (3*m)) ω:ℝ)^p
        ∂LPP.iid LPP.uniformWeights) ≤ K := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((R+1)*(3*D))
  have hL' : 0 < L := by
    exact_mod_cast ((show (0:ℝ) ≤ (R+1)*(3*D) by positivity).trans_lt hL)
  obtain ⟨Q,hQ,HQ⟩ := choose_ancestor_bins D hD L
  let l₀ := (2*L+3)*(T₀+1)+⌈2*E*S⌉₊+1
  obtain ⟨K,hK,HK⟩ := visitorMiddle_moments p (γ/2) ((1+2*L)*C*(8/γ^2)) δ
    (by positivity) (by positivity) hδ hδ' Q l₀ hQ
  refine ⟨K,hK,?_⟩
  intro m hm b d v hv W A hA hW hWm HR hloss ι _ Bm slope f hfull hshort
  have hsize : (R+1)*(W (3*m):ℝ) ≤ (L:ℝ)*W m := by
    have hh := (HR m (3*m) hm (by omega)).1
    rw [show D*(↑(3*m:ℕ):ℝ)/m = 3*D by
          push_cast
          field_simp] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ R+1)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hL.le (by positivity)
  apply HK m v (W (3*m)) slope f
  intro u hu l hl
  have hu' : u+m ≤ 3*m := by omega
  have hl' : 0 < l := by unfold l₀ at hl; omega
  have hln : (2*L+3)*(T₀+1) < l := by unfold l₀ at hl; omega
  have hlarge : 2*E*S ≤ l := (Nat.le_ceil _).trans (by exact_mod_cast
    (show ⌈2*E*S⌉₊ ≤ l by unfold l₀ at hl; omega))
  let bad := fun i => splitVisitorBad slope f (3*m) m u i l L (W (3*m)) (W m) b d v (A (3*m)) (A m) R S
  refine visitorOuter_padded slope f (3*m) (W (3*m)) hu' b d v hv l L Q (T₀+1) hm hl' hQ
    (by omega) hln W A D E S hD hE hS.le hA hW hWm HR hlarge
    (fun w hw => HQ l (W m) w hl' hw) δ _ hδ.le bad ?_ (fun n hn => hloss n (by omega)) ?_
  · exact fun i => splitVisitorBad_prob slope f (3*m) m u i l L _ _ _ _ _ _ _ R S γ C hl' hγ hC hfull hshort
  · exact fun i => splitVisitorGood slope f (3*m) m u i l L _ _ _ _ _ _ _ R S hu' hl' hL' (hW m) (hA m) hsize

#print axioms joint_visitor_moments
end KpzJumpAudit.FiniteLPP
