import JumpTubeReceiveTrace

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- An incoming positive birth of age k at the edge ending at (t,x).
The definition only reads the unshifted array. -/
def tubeReceivedAt (B C : BusemannField) (t x : ℤ) (k : ℕ) : Set Environment :=
  {ω | actualPairDifference B C ω t (x-1) < actualPairDifference B C ω t x ∧
       (actualPairLabel B C (t - (↑(k+1:ℕ):ℤ)) (k+1) ω x).1 = 1}

def tubeReceivedWindow (B C : BusemannField) (t x : ℤ) (m : ℕ) : Set Environment :=
  ⋃ k ∈ Finset.Ico m (4*m), tubeReceivedAt B C t x k

theorem tubeReceivedAt_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C)
    (t x : ℤ) (k : ℕ) : MeasurableSet (tubeReceivedAt B C t x k) := by
  have hZ (i : ℤ) : Measurable fun ω => actualPairDifference B C ω t i :=
    (((measurable_pi_apply i).comp ((measurable_H _).comp (actualTiltState_measurable C hC))).sub
     ((measurable_pi_apply i).comp ((measurable_H _).comp (actualTiltState_measurable B hB))))
  exact (measurableSet_lt (hZ _) (hZ _)).inter (measurableSet_eq_fun
    (measurable_fst.comp (actualPairLabel_measurable B C hB hC _ _ _)) measurable_const)

theorem tubeReceivedWindow_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C)
    (t x : ℤ) (m : ℕ) : MeasurableSet (tubeReceivedWindow B C t x m) :=
  Finset.measurableSet_biUnion _ fun k _ => tubeReceivedAt_measurable B C hB hC t x k

variable {Bm d e : ℝ} (f : UniformTilt Bm d) (g : UniformTilt Bm e)

/-- An admissible original sample needs the row recursion and the strict
increment at the left edge of each positive label class. -/
def TubeReceiveGood (ω : Environment) : Prop :=
  (∀ t, f.profile t ω = update (fun i => ω (-(LPP.site i t))) (f.profile (t-1) ω)) ∧
  (∀ t, g.profile t ω = update (fun i => ω (-(LPP.site i t))) (g.profile (t-1) ω)) ∧
  ∀ (t : ℤ) (j : ℕ),
    let A := actualPairLabel f.B g.B (t - (↑(j+1:ℕ):ℤ)) (j+1) ω
    let Z := actualPairDifference f.B g.B ω t
    ∀ x, A (x-1) ≠ A x ∧ 0 < (A x).1 → Z (x-1) < Z x

theorem tubeReceiveGood_ae (hde : d ≤ e) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, TubeReceiveGood f g ω := by
  have hg := actual_pairLabel_geometry LPP.uniform_conditionB
    (uniform_contact_interior d) (uniform_contact_interior e) (uniform_contact_antitone hde)
    f.buse g.buse f.law g.law f.rep g.rep f.limit g.limit
  filter_upwards [actualTiltState_update f.law f.rep, actualTiltState_update g.law g.rep,
    hg] with ω hF hG h
  refine ⟨hF, hG, ?_⟩
  intro t j A Z x
  have hh := (h (t - (↑(j+1:ℕ):ℤ)) (j+1)).2 x
  rw [sub_add_cancel] at hh
  exact hh.1

/-- Cut a received birth at an intermediate layer. Only the two
endpoints in the lower-tilt profile need to be in the target tube. -/
theorem tubeReceivedAt_cut {ω : Environment} (hgood : TubeReceiveGood f g ω)
    {k h : ℕ} (hh : h ≤ k) (hω : ω ∈ receivedBirth f.B g.B k) :
    ∃ x ∈ Ioc (backTrace (fun t => f.profile t ω) h 0 (-1))
        (backTrace (fun t => f.profile t ω) h 0 0),
      ω ∈ tubeReceivedAt f.B g.B (-(h:ℤ)) x (k-h) := by
  let F := fun t => f.profile t ω
  let G := fun t => g.profile t ω
  let w := fun t i => ω (-(LPP.site i t))
  let u := backTrace F h 0 (-1)
  let y := backTrace F h 0 0
  have htr := receivedBirth_trace hω
  have hc : ∀ j ≤ k, backTrace F j 0 0 = backTrace G j 0 0 := htr.1
  have hu : u ≤ y := backTrace_terminal_mono F h 0 (by norm_num)
  have hl := tube_label_cut F G k h hh hc htr.2
  have hdiff : actualPairDifference f.B g.B ω (-(h:ℤ)) u <
      actualPairDifference f.B g.B ω (-(h:ℤ)) y := by
    have h₁ := tube_trace_difference F G w hgood.1 hgood.2.1 h 0 (-1)
    have h₂ := tube_trace_difference G F w hgood.2.1 hgood.1 h 0 0
    rw [zero_sub] at h₁
    rw [zero_sub, ← hc h hh] at h₂
    have h₀ : G 0 (-1) - F 0 (-1) < G 0 0 - F 0 0 := hω.1
    change G (-(h:ℤ)) u - F (-(h:ℤ)) u < G (-(h:ℤ)) y - F (-(h:ℤ)) y
    unfold u y
    linarith only [h₁, h₂, h₀]
  exact tube_label_start _ _ (hgood.2.2 (-(h:ℤ)) (k-h)) u y hu hdiff hl

/-- At the cut layer compare each tilt across the two arrays.
Agreement of increments is needed only on interior edges. -/
def TubeReceiveAgreement (ω η : Environment) (m h : ℕ) (L U : ℤ) : Prop :=
  (∀ x ∈ Icc L U, ∀ n ≤ 4*m,
    backTrace (fun t => f.profile t ω) n (-(h:ℤ)) x =
    backTrace (fun t => f.profile t η) n (-(h:ℤ)) x) ∧
  (∀ x ∈ Ioc L U, f.profile (-(h:ℤ)) ω x - f.profile (-(h:ℤ)) ω (x-1) =
    f.profile (-(h:ℤ)) η x - f.profile (-(h:ℤ)) η (x-1))

theorem tubeReceivedAt_transfer {ω η : Environment} {m h : ℕ} {L U : ℤ}
    (hf : TubeReceiveAgreement f ω η m h L U)
    (hg : TubeReceiveAgreement g ω η m h L U)
    {x : ℤ} (hx : x ∈ Ioc L U) {k : ℕ} (hk : k < 4*m)
    (hw : ω ∈ tubeReceivedAt f.B g.B (-(h:ℤ)) x k) :
    η ∈ tubeReceivedAt f.B g.B (-(h:ℤ)) x k := by
  let t := -(h:ℤ)
  have hx' : x ∈ Icc L U := ⟨hx.1.le, hx.2⟩
  constructor
  · have he := hf.2 x hx
    have he' := hg.2 x hx
    have hz : g.profile t ω (x-1) - f.profile t ω (x-1) <
        g.profile t ω x - f.profile t ω x := hw.1
    change g.profile t η (x-1) - f.profile t η (x-1) < g.profile t η x - f.profile t η x
    unfold t at *
    linarith only [he, he', hz]
  · have hh := (tube_label_trace (fun s => f.profile s ω) (fun s => g.profile s ω) k t x).mp hw.2
    apply (tube_label_trace (fun s => f.profile s η) (fun s => g.profile s η) k t x).mpr
    unfold t at *
    constructor
    · intro j hj
      rw [← hf.1 x hx' j (by omega), ← hg.1 x hx' j (by omega)]
      exact hh.1 j hj
    · rw [← hf.1 x hx' _ hk, ← hg.1 x hx' _ hk]
      exact hh.2

/-- Propagation from the origin in the original array to an actual
edge at depth h in the second array. The latter is arbitrary and need
not satisfy a typical-sample condition. -/
theorem tubeReceive_forward {ω η : Environment} {m h : ℕ} {L U : ℤ}
    (hgood : TubeReceiveGood f g ω) (hh : h ≤ m)
    (hl : L ≤ backTrace (fun t => f.profile t ω) h 0 (-1))
    (hu : backTrace (fun t => f.profile t ω) h 0 0 ≤ U)
    (hf : TubeReceiveAgreement f ω η m h L U)
    (hg : TubeReceiveAgreement g ω η m h L U)
    (hw : ω ∈ ageWindow f.B g.B (2*m) (4*m)) :
    ∃ x ∈ Ioc L U, η ∈ tubeReceivedWindow f.B g.B (-(h:ℤ)) x m := by
  obtain ⟨k, hk, hω⟩ := mem_iUnion₂.mp hw
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
  obtain ⟨x, hx, hx'⟩ := tubeReceivedAt_cut f g hgood (show h ≤ k by omega) hω
  have hL : x ∈ Ioc L U := ⟨hl.trans_lt hx.1, hx.2.trans hu⟩
  exact ⟨x, hL, mem_iUnion₂.mpr ⟨k-h, Finset.mem_Ico.mpr (by omega),
    tubeReceivedAt_transfer f g hf hg hL (by omega) hx'⟩⟩

/-- The local definition agrees with translation of the origin window
almost surely. Measurability and the deterministic implication above
do not require replacing the local definition by this translate. -/
theorem tubeReceivedWindow_translate (t x : ℤ) (m : ℕ) :
    tubeReceivedWindow f.B g.B t x m =ᵐ[LPP.iid LPP.uniformWeights]
      LPP.translate (-(LPP.site x t)) ⁻¹' ageWindow f.B g.B m (4*m) := by
  have hv := uniform_contact_interior d
  have hw := uniform_contact_interior e
  let tr := LPP.translate (-(LPP.site x t))
  filter_upwards [actualPairLabel_shift hv hw f.buse g.buse x t,
    actualTiltState_translate hv f.buse (-(LPP.site x t)),
    actualTiltState_translate hw g.buse (-(LPP.site x t))] with ω hl hF hG
  have hZ : (actualPairDifference f.B g.B ω t (x-1) < actualPairDifference f.B g.B ω t x) ↔
      tr ω ∈ originChange f.B g.B := by
    unfold tr originChange actualPairDifference
    simp only [mem_ofPred_eq, hF, hG, H_shift, zero_add, show -1+x = x-1 by omega]
    constructor <;> intro h <;> linarith
  have hi (k : ℕ) : ω ∈ tubeReceivedAt f.B g.B t x k ↔ tr ω ∈ receivedBirth f.B g.B k := by
    have he := congrArg Prod.fst (hl (- (↑(k+1:ℕ):ℤ)) (k+1) 0)
    dsimp only at he
    rw [zero_add, show - (↑(k+1:ℕ):ℤ) + t = t - (↑(k+1:ℕ):ℤ) by omega] at he
    simp only [tubeReceivedAt, receivedBirth, mem_ofPred_eq, mem_inter_iff, hZ, ← he, tr]
  change ω ∈ tubeReceivedWindow f.B g.B t x m ↔ tr ω ∈ ageWindow f.B g.B m (4*m)
  simp only [tubeReceivedWindow, ageWindow, mem_iUnion, hi]

#print axioms tubeReceivedWindow_translate
#print axioms tubeReceivedAt_measurable
#print axioms tubeReceiveGood_ae
#print axioms tubeReceivedAt_cut
#print axioms tubeReceivedAt_transfer
#print axioms tubeReceive_forward
end KpzJumpAudit.FiniteLPP
