import JumpUniformMarginLimits
import JumpFiniteExpectedInsertion

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

/-- The vertical stop-loss inequality (Appendix (16.2)), stated in
un-centered coordinates to avoid a silent price change in the coupling. -/
theorem uniform_vertical_stoploss (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      (∀ a b,Integrable (fun ω=>B ω a b) (iid uniformWeights)) ∧
      ∀ (r u : ℤ),0<r → 0<u →
      let C := rightSource r u
      let q := price uniformWeights (label uniformWeights (deriv (simplex uniformWeights) v))
      ∀ᵐ p : ℝ ∂volume,
        (∫ w : (Site→ℝ)×ℝ,leftInsertionGain q (p-B w.1 0 C) w.2 ∂(iid uniformWeights).prod uniformWeights)≤
          (∫ ω,max 0 (p-q-B ω 0 (C+down)) ∂iid uniformWeights)-
          (∫ ω,max 0 (p-B ω 0 C) ∂iid uniformWeights) := by
  obtain ⟨B,hM,hB,hI,hL1⟩ := uniform_direction_integrable_B v hv
  refine ⟨B,hM,hB,hI,?_⟩
  intro r u hr hu
  let C := rightSource r u
  let q := price uniformWeights (label uniformWeights (deriv (simplex uniformWeights) v))
  obtain ⟨z,hz⟩ := direction_exists hv
  let X (ω : Site→ℝ) := -B ω 0 C
  have hX : Measurable X := ((measurable_pi_apply C).comp ((measurable_pi_apply (0:Site)).comp hM)).neg
  let a (i : Bool) := if i then C+down else 0
  let base (i : Bool) := if i then -q else 0
  let slopeP (i : Bool) : ℝ := if i then 1 else 0
  filter_upwards [ae_price_no_tie (P:=iid uniformWeights) X hX,
    uniform_competition_right_term r u hr.le hu.le z v hv hz a base slopeP] with p hno hR
  have hzero : ∀ᵐ ω ∂iid uniformWeights, p-B ω 0 C≠0 := by
    rw [ae_iff]
    simpa [X,sub_eq_add_neg] using hno
  have hleft := leftGain_tendsto_expectation (iid uniformWeights) uniformWeights
    (readableWeight_ae_upper uniformWeights uniform_conditionB)
    (fun n ω=>margin ω p C (z n)) (fun ω=>p-B ω 0 C)
    (fun n=>margin_measurable p C (z n)) (hzero.and (margin_tendsto_ae v B z hz hB p C)) q
  have hdiff := (uniform_stopLoss_margin v B z hz hI hL1 (p-q) (C+down)).sub
    (uniform_stopLoss_margin v B z hz hI hL1 p C)
  let T (n : ℕ) := (layer (z n)+u).toNat
  let W (n : ℕ) := finiteCompetitionField p r u hr.le hu.le (T n)
  let R (n : ℕ) := ∫ ω,positiveTest (margin (W n ω) p C (z n)) *
    (twoPriced ω (p-q) (C+down) (z n)-twoPriced ω (p-q) (C+down) (z n+down)-q) ∂iid uniformWeights
  have hR' : Tendsto R atTop (𝓝 0) := by
    apply hR.congr'
    filter_upwards [hz.eventually_le hv 0] with n hn
    have hT : (T n:ℤ)=layer (z n)+u :=
      Int.toNat_of_nonneg (reachable_time_nonneg r u hr.le hu.le (Or.inl hn))
    have he : (fun i=>base i+p*slopeP i)=(fun i : Bool=>if i then p-q else 0) := by
      funext i; cases i <;> simp [base,slopeP,sub_eq_add_neg,add_comm]
    have hzprev : z n-(0,1)=z n+down := by ext <;> simp [down,sub_eq_add_neg]
    unfold R
    rw [he,hzprev]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    have hY := finiteCompetition_margin_cone p r u hr.le hu.le (T n) ω (z n) hT.ge
    change margin (W n ω) p C (z n)=coneMargin p r u z n (reachOutput p r u hr.le hu.le ω) at hY
    dsimp only
    rw [←hY,twoPriced_eq_maxBool,twoPriced_eq_maxBool]
  have hsum := hleft.add hR'
  rw [add_zero] at hsum
  apply le_of_tendsto_of_tendsto hsum hdiff
  filter_upwards [hz.eventually_le hv 0,hz.eventually_le hv C] with n hA hC
  exact finite_expected_insertion uniformWeights uniform_conditionB p q r u hr hu (z n) hA hC

#print axioms uniform_vertical_stoploss
end KpzJumpAudit
