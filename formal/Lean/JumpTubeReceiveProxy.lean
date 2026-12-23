import JumpTubeReceivePoint

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem tubeReceivedWindow_rate {Bm d e : ℝ} (f : UniformTilt Bm d) (g : UniformTilt Bm e)
    (hde : d ≤ e) (t x : ℤ) (m : ℕ) :
    (LPP.iid LPP.uniformWeights).real (tubeReceivedWindow f.B g.B t x m) ≤
      3 * (m:ℝ) * (LPP.iid LPP.uniformWeights).real (actualBirthSurvival f.B g.B m) := by
  let μ := LPP.iid LPP.uniformWeights
  rw [measureReal_congr (tubeReceivedWindow_translate f g t x m),
    (LPP.iid_translate LPP.uniformWeights _).measureReal_preimage
      (ageWindow_measurable _ _ f.rep.1 g.rep.1 _ _).nullMeasurableSet,
    ageWindow_rate f g hde]
  calc
    _ ≤ ∑ _k ∈ Finset.Ico m (4*m), μ.real (actualBirthSurvival f.B g.B m) := by
      refine Finset.sum_le_sum fun k hk => measureReal_mono ?_ (measure_ne_top _ _)
      exact actualBirthAt_truncate f.B g.B k m (Finset.mem_Ico.mp hk).1 0 0
    _ = _ := by
      rw [Finset.sum_const, Nat.card_Ico, show 4*m - m = 3*m by omega, nsmul_eq_mul]
      push_cast
      rfl

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)
    {J : Type*} (lo hi : J → Icc a b)

/-- There is a received birth in the older layer at some edge or
tilt cell of the prescribed finite window. -/
def tubeReceiveProxy (m h : ℕ) (L U : ℤ) : Set Environment :=
  ⋃ j, ⋃ x ∈ Finset.Icc L U, tubeReceivedWindow (f (lo j)).B (f (hi j)).B (-(h:ℤ)) x m

theorem tubeReceiveProxy_measurable [Countable J] (m h : ℕ) (L U : ℤ) :
    MeasurableSet (tubeReceiveProxy f lo hi m h L U) :=
  MeasurableSet.iUnion fun j => Finset.measurableSet_biUnion _ fun _ _ =>
    tubeReceivedWindow_measurable _ _ (f (lo j)).rep.1 (f (hi j)).rep.1 _ _ _

theorem tubeReceiveProxy_good_ae [Countable J] (hord : ∀ j, lo j ≤ hi j) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ j, TubeReceiveGood (f (lo j)) (f (hi j)) ω :=
  ae_all_iff.mpr fun j => tubeReceiveGood_ae _ _ (hord j)

theorem tubeReceiveProxy_forward {ω η : Environment} {m h : ℕ} {L U : ℤ} (j : J)
    (hgood : TubeReceiveGood (f (lo j)) (f (hi j)) ω) (hh : h ≤ m)
    (hl : L ≤ backTrace (fun t => (f (lo j)).profile t ω) h 0 (-1))
    (hu : backTrace (fun t => (f (lo j)).profile t ω) h 0 0 ≤ U)
    (hf : TubeReceiveAgreement (f (lo j)) ω η m h L U)
    (hg : TubeReceiveAgreement (f (hi j)) ω η m h L U)
    (hw : ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)) :
    η ∈ tubeReceiveProxy f lo hi m h L U := by
  obtain ⟨x, hx, he⟩ := tubeReceive_forward _ _ hgood hh hl hu hf hg hw
  exact mem_iUnion.mpr ⟨j, mem_iUnion₂.mpr ⟨x, Finset.mem_Icc.mpr ⟨hx.1.le,hx.2⟩, he⟩⟩

theorem tubeReceiveProxy_rate [Fintype J] (hord : ∀ j, lo j ≤ hi j)
    (m h : ℕ) (L U : ℤ) :
    (LPP.iid LPP.uniformWeights).real (tubeReceiveProxy f lo hi m h L U) ≤
      ((Finset.Icc L U).card : ℝ) * (3*m) * ∑ j, (LPP.iid LPP.uniformWeights).real
        (actualBirthSurvival (f (lo j)).B (f (hi j)).B m) := by
  let μ := LPP.iid LPP.uniformWeights
  unfold tubeReceiveProxy
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ Finset.Icc L U, 3 * (m:ℝ) * μ.real
        (actualBirthSurvival (f (lo j)).B (f (hi j)).B m) :=
      Finset.sum_le_sum fun x _ => tubeReceivedWindow_rate _ _ (hord j) _ x m
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]

#print axioms tubeReceivedWindow_rate
#print axioms tubeReceiveProxy_measurable
#print axioms tubeReceiveProxy_good_ae
#print axioms tubeReceiveProxy_forward
#print axioms tubeReceiveProxy_rate
end KpzJumpAudit.FiniteLPP
