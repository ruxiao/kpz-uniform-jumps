import JumpJointVisitorMoments
import JumpBirthLocal
import JumpCompactTimeRatio
import JumpAncestorBinLossCompact
import JumpUniformCompactAllLossStrip
import JumpScaleAdd

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem visitor_inner_scale_ratio (A B W Y c d ρ ε : ℝ)
    (ha : 0 < A) (hb : A ≤ B) (hw : 0 < W) (hy : 0 < Y) (hc : 0 < c) (hd : 0 < d)
    (hρ : 0 < ρ) (hε : ε ≤ ρ/(c*d)) (h₁ : W ≤ d*A^2) (h₂ : B^2 ≤ c*Y) :
    ε*B/Y ≤ ρ*A/W := by
  have hb' : 0 < B := ha.trans_le hb
  apply (div_le_div_iff₀ hy hw).mpr
  have h : B * W ≤ c*d*A*Y := calc
    B * W ≤ B * (d*A^2) := by gcongr
    _ = d*A*(B*A) := by ring
    _ ≤ d*A*(B*B) := by gcongr
    _ ≤ d*A*(c*Y) := by rw [← pow_two B]; gcongr
    _ = _ := by ring
  calc
    ε*B*W ≤ ρ/(c*d)*B*W := by gcongr
    _ = ρ/(c*d)*(B*W) := by ring
    _ ≤ ρ/(c*d)*(c*d*A*Y) := by gcongr
    _ = ρ*A*Y := by field_simp

def BirthScaleComparison (a e : ℝ) (r : ℕ) (C₁ C₂ C₃ : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ d : Icc a e,
    let A := birthScale m d
    let W := (birthWidth r m d : ℝ)
    ((3*m:ℕ):ℝ) ≤ C₁*W*A^2 ∧ A^2 ≤ C₂*W ∧ W ≤ C₃*A^2

/-- Joint moment estimate for the measurable middle count at all
positive integer moments, uniformly over arbitrary finite slope sets. -/
theorem uniform_joint_visitor_compact (a e Bm : ℝ) (hae : a ≤ e) (hBm : 0 < Bm)
    (f₀ : ∀ d : Icc a e, UniformTilt Bm d) :
    ∃ (r : ℕ) (ε C₁ C₂ C₃ : ℝ), 10 ≤ r ∧ 0 < ε ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    BirthScaleComparison a e r C₁ C₂ C₃ ∧
    ∀ p : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ), 0 < m → ∀ d : Icc a e,
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j)),
      (∀ j, |slope j - d| ≤ ε * birthScale m d / birthWidth r m d) →
      (∫ ω, (visitorMiddle slope f (3*m) m (2*m) (uniformContact d) 0 (birthWidth r m d) ω:ℝ)^p
        ∂LPP.iid LPP.uniformWeights) ≤ K := by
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
  intro p
  obtain ⟨K,hK,HK⟩ := joint_visitor_moments p D E R S γ C (1-η) T₀ hD hE hR hS hγ hC
    (by linarith) (by linarith)
  refine ⟨K,hK,?_⟩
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

#print axioms uniform_joint_visitor_compact
end KpzJumpAudit.FiniteLPP
