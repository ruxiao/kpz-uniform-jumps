import JumpTubeAgreementPrefix
import JumpUniformJumpGrid

set_option maxHeartbeats 1400000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Common good set for the two outer slopes and one interior slope. -/
def TubeTripleGood (d₁ e d₂ : ℝ) (B₁ B B₂ : BusemannField) (ω : Environment) : Prop :=
  TubeGood d₁ B₁ ω ∧ TubeGood e B ω ∧ TubeGood d₂ B₂ ω

/-- Agreement on the full backward trace and all within-layer differences.
The layer t may be any integer, in particular t = -h. -/
structure TubeAgreement (B : BusemannField) (ω η : Environment) (t L U : ℤ) : Prop where
  trace : ∀ x ∈ Icc L U, ∀ k : ℕ,
    backTrace (fun u => H u (actualTiltState B ω)) k t x =
    backTrace (fun u => H u (actualTiltState B η)) k t x
  busemann : ∀ x ∈ Icc L U, ∀ y ∈ Icc L U,
    B ω (-(site x t)) (-(site y t)) = B η (-(site x t)) (-(site y t))
  increment : ∀ x ∈ Icc L U, x-1 ∈ Icc L U →
    H t (actualTiltState B ω) x - H t (actualTiltState B ω) (x-1) =
    H t (actualTiltState B η) x - H t (actualTiltState B η) (x-1)

variable {d₁ e d₂ : ℝ} {B₁ B B₂ : BusemannField} {C : Set LPP.Site}
  {ω η : Environment} {t L U : ℤ}

theorem tubeTripleGood_ae
    (h₁ : BusemannLimit uniformWeights (uniformContact d₁) B₁)
    (h : BusemannLimit uniformWeights (uniformContact e) B)
    (h₂ : BusemannLimit uniformWeights (uniformContact d₂) B₂) :
    ∀ᵐ ω ∂iid uniformWeights, TubeTripleGood d₁ e d₂ B₁ B B₂ ω :=
  (tubeGood_ae h₁).and ((tubeGood_ae h).and (tubeGood_ae h₂))

/-- Two environments with the same tube weights and with both outer
rays confined to the tube give exactly the same middle trace. We do
not need any confinement assumption on the middle slope. -/
theorem tube_agreement (hd : d₁ < e) (he : e < d₂)
    (hω : TubeTripleGood d₁ e d₂ B₁ B B₂ ω) (hη : TubeTripleGood d₁ e d₂ B₁ B B₂ η)
    (hc : TubeConvex C) (hw : EqOn ω η C)
    (hCω : TubeEnvelopes C B₁ B₂ ω t L U) (hCη : TubeEnvelopes C B₁ B₂ η t L U) :
    TubeAgreement B ω η t L U := by
  let z := layerTarget (uniformContact e)
  have hv := uniform_contact_interior e
  have hz : InDirection (uniformContact e) z := layerTarget_direction _ hv
  have hshared (x : ℤ) (hx : x ∈ Icc L U) : ∀ᶠ n in atTop,
      passageTo ω (-(site x t)) (z n) = passageTo η (-(site x t)) (z n) ∧
      ∃ p : LPP.Path (-(site x t)) (z n), p.IsGeodesic ω ∧ p.IsGeodesic η := by
    filter_upwards [tube_eventual_trapped hω.1 hω.2.2 hd he hc hx hCω hz,
      tube_eventual_trapped hη.1 hη.2.2 hd he hc hx hCη hz,
      hz.eventually_le hv (-(site x t))] with n hn hn' hle
    exact tube_common_optimizer hw hle hn hn'
  have hb (x : ℤ) (hx : x ∈ Icc L U) (y : ℤ) (hy : y ∈ Icc L U) :
      B ω (-(site x t)) (-(site y t)) = B η (-(site x t)) (-(site y t)) := by
    refine tendsto_nhds_unique ((hω.2.1.limit _ _).congr' ?_) (hη.2.1.limit _ _)
    filter_upwards [hshared x hx,hshared y hy] with n h₁ h₂
    exact congrArg₂ (· - ·) h₁.1 h₂.1
  refine ⟨?_,hb,?_⟩
  · intro x hx k
    obtain ⟨n,hn,hw',hη'⟩ := ((hshared x hx).and
      ((hω.2.1.prefix_stable (-(site x t)) k).and (hη.2.1.prefix_stable (-(site x t)) k))).exists
    obtain ⟨p,hp,hp'⟩ := hn.2
    have hr := (hw' p hp).symm.trans (hη' p hp')
    rw [tube_ray_eq,tube_ray_eq] at hr
    simpa only [site,Prod.fst_neg,neg_inj] using congrArg Prod.fst hr
  · intro x hx hy
    have h₁ := hω.2.1.cocycle (-(site x t)) (-(site (x-1) t)) 0
    have h₂ := hη.2.1.cocycle (-(site x t)) (-(site (x-1) t)) 0
    have eq := hb x hx (x-1) hy
    unfold H increment height actualTiltState
    linarith only [h₁,h₂,eq]

theorem TubeAgreement.J {F : UniformBusemannFamily}
    (h : TubeAgreement (F.B e) ω η t L U) (x : ℤ) (hx : x ∈ Icc L U) (hx' : x-1 ∈ Icc L U) :
    F.J (-(site x t)) e ω = F.J (-(site x t)) e η := by
  have hs : -(site x t) + (1,-1) = -(site (x-1) t) := by
    ext <;> simp only [site,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;> omega
  unfold UniformBusemannFamily.J
  rw [hs]
  exact h.busemann x hx (x-1) hx'

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → Environment}

/-- Any coupling with the two specified iid marginals is allowed.
All tubes and all starting intervals are tested on the same full event. -/
theorem tube_agreement_ae (hX : MeasurePreserving X μ (iid uniformWeights))
    (hY : MeasurePreserving Y μ (iid uniformWeights)) (hd : d₁ < e) (he : e < d₂)
    (h₁ : BusemannLimit uniformWeights (uniformContact d₁) B₁)
    (h : BusemannLimit uniformWeights (uniformContact e) B)
    (h₂ : BusemannLimit uniformWeights (uniformContact d₂) B₂) :
    ∀ᵐ ξ ∂μ, ∀ (C : Set LPP.Site) (t L U : ℤ), TubeConvex C → EqOn (X ξ) (Y ξ) C →
      TubeEnvelopes C B₁ B₂ (X ξ) t L U → TubeEnvelopes C B₁ B₂ (Y ξ) t L U →
      TubeAgreement B (X ξ) (Y ξ) t L U := by
  have hg := tubeTripleGood_ae h₁ h h₂
  filter_upwards [hX.quasiMeasurePreserving.ae hg,hY.quasiMeasurePreserving.ae hg]
    with ξ hx hy C t L U
  exact tube_agreement hd he hx hy

theorem tube_agreement_grid_ae {ι : Type*} [Countable ι]
    (hX : MeasurePreserving X μ (iid uniformWeights))
    (hY : MeasurePreserving Y μ (iid uniformWeights))
    (h₁ : BusemannLimit uniformWeights (uniformContact d₁) B₁)
    (h₂ : BusemannLimit uniformWeights (uniformContact d₂) B₂)
    {Bm : ℝ} (s : ι → ℝ) (f : ∀ i, UniformTilt Bm (s i)) :
    ∀ᵐ ξ ∂μ, ∀ (C : Set LPP.Site) (t L U : ℤ), TubeConvex C → EqOn (X ξ) (Y ξ) C →
      TubeEnvelopes C B₁ B₂ (X ξ) t L U → TubeEnvelopes C B₁ B₂ (Y ξ) t L U →
      ∀ i, d₁ < s i → s i < d₂ → TubeAgreement (f i).B (X ξ) (Y ξ) t L U := by
  have hg : ∀ᵐ ω ∂iid uniformWeights, ∀ i, TubeTripleGood d₁ (s i) d₂ B₁ (f i).B B₂ ω :=
    ae_all_iff.mpr fun i => tubeTripleGood_ae h₁ (f i).buse h₂
  filter_upwards [hX.quasiMeasurePreserving.ae hg,hY.quasiMeasurePreserving.ae hg]
    with ξ hx hy C t L U hc hw hC hD i hd he
  exact tube_agreement hd he (hx i) (hy i) hc hw hC hD

#print axioms tubeTripleGood_ae
#print axioms tube_agreement
#print axioms TubeAgreement.J
#print axioms tube_agreement_ae
#print axioms tube_agreement_grid_ae
end KpzJumpAudit.FiniteLPP
