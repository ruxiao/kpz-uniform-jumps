import JumpTubeAgreement
import JumpTubeReceiveProxy

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {d₁ e d₂ : ℝ} {B₁ B B₂ : BusemannField} {C : Set LPP.Site}
  {ω η : Environment} {L U : ℤ} {m h : ℕ} {a b Bm : ℝ}

theorem TubeAgreement.receive {f : UniformTilt Bm e}
    (hh : TubeAgreement f.B ω η (-(h:ℤ)) L U) (m : ℕ) :
    TubeReceiveAgreement f ω η m h L U := by
  refine ⟨fun x hx k _ => hh.trace x hx k,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := hx
  exact hh.increment x ⟨h₁.le,h₂⟩ ⟨by omega,by omega⟩

theorem tube_trace_order_ae
    (h₁ : BusemannLimit uniformWeights (uniformContact d₁) B₁)
    (h₂ : BusemannLimit uniformWeights (uniformContact d₂) B₂)
    (hd : d₁ ≤ d₂) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ (n : ℕ) (t x : ℤ),
      backTrace (fun u => H u (actualTiltState B₁ ω)) n t x ≤
      backTrace (fun u => H u (actualTiltState B₂ ω)) n t x := by
  filter_upwards [actual_direction_profile_order (uniform_contact_interior d₂)
    (uniform_contact_interior d₁) (uniform_contact_antitone hd) h₂ h₁] with ω hω
  refine backTrace_tilt_order _ _ fun t x => ?_
  simpa only [sub_add_cancel] using hω t (x-1)

/-- Two tests from the origin to the cut in the original sample. -/
def TubeCutEndpoints (B₁ B₂ : BusemannField) (ω : Environment) (h : ℕ) (L U : ℤ) : Prop :=
  L ≤ backTrace (fun u => H u (actualTiltState B₁ ω)) h 0 (-1) ∧
    backTrace (fun u => H u (actualTiltState B₂ ω)) h 0 0 ≤ U

variable {J : Type*} [Countable J] (f : ∀ d : Icc a b, UniformTilt Bm d)
    (lo hi : J → Icc a b)

/-- A single null set can be discarded in each marginal, before choosing
a time, cut, tube, pair of environments or witnessing mesh cell. -/
theorem tube_agreement_proxy
    (h₁ : BusemannLimit uniformWeights (uniformContact d₁) B₁)
    (h₂ : BusemannLimit uniformWeights (uniformContact d₂) B₂)
    (hord : ∀ j, lo j ≤ hi j) (hL : ∀ j, d₁ < lo j) (hU : ∀ j, (hi j:ℝ) < d₂) :
    ∃ N : Set Environment, (iid uniformWeights).real N = 0 ∧
      ∀ {C : Set LPP.Site} {m h : ℕ} {L U : ℤ}, h ≤ m → TubeConvex C →
      ∀ {ω η : Environment}, EqOn ω η C → ω ∉ N → η ∉ N → TubeCutEndpoints B₁ B₂ ω h L U →
      TubeEnvelopes C B₁ B₂ ω (-(h:ℤ)) L U → TubeEnvelopes C B₁ B₂ η (-(h:ℤ)) L U →
      ω ∈ ⋃ j, ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m) →
      η ∈ tubeReceiveProxy f lo hi m h L U := by
  let P := fun ω : Environment => ∀ j,
    TubeReceiveGood (f (lo j)) (f (hi j)) ω ∧
    TubeTripleGood d₁ (lo j) d₂ B₁ (f (lo j)).B B₂ ω ∧
    TubeTripleGood d₁ (hi j) d₂ B₁ (f (hi j)).B B₂ ω ∧
    ∀ (n : ℕ) (t x : ℤ),
      backTrace (fun u => H u (actualTiltState B₁ ω)) n t x ≤
        backTrace (fun u => (f (lo j)).profile u ω) n t x ∧
      backTrace (fun u => (f (lo j)).profile u ω) n t x ≤
        backTrace (fun u => H u (actualTiltState B₂ ω)) n t x
  have hp : ∀ᵐ ω ∂iid uniformWeights, P ω := by
    refine ae_all_iff.mpr fun j => ?_
    have hd : (lo j:ℝ) ≤ d₂ := (show (lo j:ℝ) ≤ hi j from hord j).trans (hU j).le
    filter_upwards [tubeReceiveGood_ae (f (lo j)) (f (hi j)) (show (lo j:ℝ) ≤ hi j from hord j),
      tubeTripleGood_ae h₁ (f (lo j)).buse h₂,
      tubeTripleGood_ae h₁ (f (hi j)).buse h₂,
      tube_trace_order_ae h₁ (f (lo j)).buse (hL j).le,
      tube_trace_order_ae (f (lo j)).buse h₂ hd] with ω hg hl hu hl' hu'
    exact ⟨hg,hl,hu,fun n t x => ⟨hl' n t x,hu' n t x⟩⟩
  refine ⟨{ω | ¬P ω},?_,?_⟩
  · have hz : (iid uniformWeights) {ω | ¬P ω} = 0 := ae_iff.mp hp
    rw [Measure.real,hz,ENNReal.toReal_zero]
  intro C m h L U hh hc ω η hw hω hη hcut hC hD hmem
  obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
  obtain ⟨hg,hl,hu,horder⟩ := (not_not.mp (show ¬¬P ω from hω)) j
  obtain ⟨_,hl',hu',_⟩ := (not_not.mp (show ¬¬P η from hη)) j
  have hord' : (lo j:ℝ) ≤ hi j := hord j
  have hf := tube_agreement (hL j) (hord'.trans_lt (hU j)) hl hl' hc hw hC hD
  have hg' := tube_agreement ((hL j).trans_le hord') (hU j) hu hu' hc hw hC hD
  exact tubeReceiveProxy_forward f lo hi j hg hh (hcut.1.trans (horder h 0 (-1)).1)
    ((horder h 0 0).2.trans hcut.2) (hf.receive m) (hg'.receive m) hj

#print axioms TubeAgreement.receive
#print axioms tube_trace_order_ae
#print axioms tube_agreement_proxy
end KpzJumpAudit.FiniteLPP
