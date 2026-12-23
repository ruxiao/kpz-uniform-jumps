import JumpTubeAgeTailProduct

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Both maxima are estimated on the original probability space. The
padding and translation are internal and K is independent of the tilts. -/
theorem joint_visitor_stretched_tail (D E R S γ C δ : ℝ) (T₀ : ℕ)
    (hD : 0 < D) (hE : 0 < E) (hR : 0 < R) (hS : 0 < S)
    (hγ : 0 < γ) (hC : 0 < C) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ∀ (m : ℕ), 0 < m → ∀ (b d v : ℝ), (0 ≤ v ∧ v ≤ 1) →
      ∀ (W : ℕ → ℕ) (A : ℕ → ℝ), (∀ t, 0 < A t) → (∀ t, 0 < W t) → W m ≤ m+1 →
      (∀ h T : ℕ,0<h→h≤T→(W T:ℝ)≤D*T/h*W h ∧ A T≤E*√((T:ℝ)/h)*A h) →
      (∀ n ≥ T₀, ∃ M : ℕ, ∀ N u x : ℕ, M≤x → u+(2*M+W n+n)≤N → x+M+W n+n≤N →
        (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real
          (segEvent N (middleWindowPred u n x (W n) false) b d (-A n))≤δ) →
      ∀ {ι : Type*} [Countable ι] {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j)),
      VisitTail slope f (3*m) b d v (W (3*m)) (A (3*m)) γ C R S →
      VisitTail slope f m b d v (W m) (A m) γ C R S →
      ∀ l : ℕ, (LPP.iid LPP.uniformWeights).real
        {ω | l^20 ≤ visitorMiddle slope f (3*m) m (2*m) v 0 (W (3*m)) ω} ≤
        K * exp (-ρ * √(l:ℝ)) := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((R+1)*(3*D))
  have hL' : 0 < L := by
    exact_mod_cast ((show (0:ℝ) ≤ (R+1)*(3*D) by positivity).trans_lt hL)
  obtain ⟨Q,hQ,HQ⟩ := choose_ancestor_bins D hD L
  let l₀ := (2*L+3)*(T₀+1)+⌈2*E*S⌉₊+1
  obtain ⟨K,ρ,hK,hρ,HK⟩ := tube_visitor_product_tail (γ/2) ((1+2*L)*C*(8/γ^2)) δ
    (by positivity) (by positivity) hδ hδ' Q l₀ hQ
  refine ⟨K,ρ,hK,hρ,?_⟩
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

#print axioms joint_visitor_stretched_tail

/-- Stretched exponential bound for the original measurable count,
uniform in both the center and the sampled slopes. -/
theorem uniform_joint_visitor_stretched_tail (a e Bm : ℝ) (hae : a ≤ e) (hBm : 0 < Bm)
    (f₀ : ∀ d : Icc a e, UniformTilt Bm d) :
    ∃ (r : ℕ) (ε C₁ C₂ C₃ : ℝ), 10 ≤ r ∧ 0 < ε ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    BirthScaleComparison a e r C₁ C₂ C₃ ∧
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ (m : ℕ), 0 < m → ∀ d : Icc a e,
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j)),
      (∀ j, |slope j - d| ≤ ε * birthScale m d / birthWidth r m d) →
      ∀ l : ℕ, (LPP.iid LPP.uniformWeights).real
        {ω | l^20 ≤ visitorMiddle slope f (3*m) m (2*m) (uniformContact d) 0 (birthWidth r m d) ω} ≤
        K * exp (-γ * √(l:ℝ)) := by
  obtain ⟨r,hr,HS,C₁,C₂,C₃,B,U,h₁,h₂,h₃,hB,hU,Hscale,Hloss⟩ :=
    uniform_all_scales_loss_strip_compact a e hae
  obtain ⟨D,E,hD,hE,HR⟩ :=
    uniform_scale_time_ratio_compact (Icc a e) r C₁ C₂ C₃ B U h₁ h₂ h₃ hB hU Hscale
  obtain ⟨γ,C,R,S,hγ,hC,hR,hS,Hvisit⟩ :=
    uniform_visit_linear_tail a e hae r hr HS C₃ Bm h₃ hBm
      (fun d hd n hn => (Hscale d hd n hn).2.2.1)
  obtain ⟨T₀,η,hη,hη',Hbin⟩ := uniform_ancestor_bin_loss_compact a e r Hloss
  let ρ := visitorSlopeRadius r
  have hρ : 0 < ρ := visitorSlopeRadius_pos r hr
  let ε := min ρ (ρ/(C₂*C₃))
  refine ⟨r,ε,C₁,C₂,C₃,hr,lt_min hρ (by positivity),h₁,h₂,h₃,?_,?_⟩
  · intro m hm d
    have H := Hscale d d.property (3*m) (by omega)
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  obtain ⟨K,θ,hK,hθ,HK⟩ := joint_visitor_stretched_tail D E R S γ C (1-η) T₀ hD hE hR hS hγ hC
    (by linarith) (by linarith)
  refine ⟨K,θ,hK,hθ,?_⟩
  intro m hm d ι _ _ slope f hclose
  let μ := LPP.uniformWeights
  let b := intercept (simplex μ) d
  let A := fun n => timeScale n (μ:Measure ℝᵒᵈ) b d
  let W := fun n => timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
  have hA (n : ℕ) : 0 < A n := zero_lt_one.trans_le (timeScale_ge_one _ _ _ _)
  have hW (n : ℕ) : 0 < W n := by
    let hdual : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
    exact @timeWidth_pos n μ hdual uniform_unit_ae b d _ (one_le_pow₀
      (by exact_mod_cast (show 1 ≤ r by omega)))
  have hWm : W m ≤ m+1 := by
    unfold W timeWidth timeBand
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hv := uniform_contact_interior d
  have hm' : 0 < 3*m := by omega
  refine HK m hm b d (uniformContact d) ⟨hv.1.le,hv.2.le⟩ W A hA hW hWm
    (HR d d.property) (Hbin d d.property) slope f ?_ ?_
  · apply Hvisit d d.property (f₀ d) (3*m) hm' slope f
    intro j
    apply (hclose j).trans
    change ε * A (3*m) / W (3*m) ≤ ρ * A (3*m) / W (3*m)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hA _).le) (Nat.cast_nonneg _)
  · apply Hvisit d d.property (f₀ d) m hm slope f
    intro j
    apply (hclose j).trans
    exact visitor_inner_scale_ratio (A m) (A (3*m)) (W m) (W (3*m)) C₂ C₃ ρ ε (hA _)
      (timeScale_mono (μ:Measure ℝᵒᵈ) b d (by omega))
      (by exact_mod_cast hW m) (by exact_mod_cast hW (3*m)) h₂ h₃ hρ (min_le_right _ _)
      (Hscale d d.property m hm).2.2.1 (Hscale d d.property (3*m) hm').2.1

#print axioms uniform_joint_visitor_stretched_tail
end KpzJumpAudit.FiniteLPP

