import JumpTubeAgreementDirection

set_option maxHeartbeats 1800000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem TubeGood.rayAt_fraction {d v : ℝ} {B : BusemannField} {ω : Environment}
    (h : TubeGood d B ω) (a : LPP.Site) {z : ℕ → LPP.Site} (hv : v ∈ Ioo (0:ℝ) 1)
    (hz : InDirection v z) :
    Tendsto (fun n => stepFraction (rayAt (actualTiltState B ω) a (z n)))
      atTop (𝓝 (uniformContact d)) := by
  have ht : Tendsto (fun n => (LPP.layer (z n) - LPP.layer a).toNat) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [(direction_layer_fraction hv hz).1.eventually
      (eventually_ge_atTop ((m:ℤ)+LPP.layer a))] with n hn
    omega
  exact (h.direction a).comp ht

/-- In reflected coordinates L is the physical right boundary. The
smaller slope has the larger limiting horizontal fraction. -/
theorem tube_eventual_bracket {d₁ e d₂ : ℝ} {B₁ B₂ : BusemannField} {ω : Environment}
    (h₁ : TubeGood d₁ B₁ ω) (h₂ : TubeGood d₂ B₂ ω) (hd : d₁ < e) (he : e < d₂)
    (a b : LPP.Site) {z : ℕ → LPP.Site} (hz : InDirection (uniformContact e) z) :
    ∀ᶠ n in atTop,
      Northwest (z n) (rayAt (actualTiltState B₁ ω) a (z n)) ∧
      Northwest (rayAt (actualTiltState B₂ ω) b (z n)) (z n) := by
  have hv := uniform_contact_interior e
  obtain ⟨ht,hf⟩ := direction_layer_fraction hv hz
  have hve : uniformContact e < uniformContact d₁ := uniformSlopeIso.symm.strictMono
    (show OrderDual.toDual e < OrderDual.toDual d₁ from hd)
  have hvd : uniformContact d₂ < uniformContact e := uniformSlopeIso.symm.strictMono
    (show OrderDual.toDual d₂ < OrderDual.toDual e from he)
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (LPP.layer a)),
    ht.eventually (eventually_ge_atTop (LPP.layer b)),
    hf.eventually_lt (h₁.rayAt_fraction a hv hz) hve,
    (h₂.rayAt_fraction b hv hz).eventually_lt hf hvd] with n hp ha hb h₃ h₄
  have hl := layer_rayAt h₂.update hb
  exact ⟨northwest_layer (layer_rayAt h₁.update ha).symm hp h₃.le,
    northwest_layer hl (hp.trans_eq hl.symm) h₄.le⟩

theorem TubeGood.rayAt_path {d : ℝ} {B : BusemannField} {ω : Environment}
    (h : TubeGood d B ω) (a z : LPP.Site) :
    ∃ p : LPP.Path a (rayAt (actualTiltState B ω) a z), p.IsGeodesic ω ∧
      ∀ k ≤ (LPP.layer z-LPP.layer a).toNat,
        pathVertex p k = ray (actualTiltState B ω) a k :=
  ray_geodesic_vertices _ h.update a _

def TubeEnvelopes (C : Set LPP.Site) (B₁ B₂ : BusemannField) (ω : Environment) (t L U : ℤ) :
    Prop := TraceInTube C B₁ ω t L ∧ TraceInTube C B₂ ω t U

def TubeTrapped (C : Set LPP.Site) (ω : Environment) (a z : LPP.Site) : Prop :=
  ∀ p : LPP.Path a z, p.IsGeodesic ω → ∀ k ≤ p.length, pathVertex p k ∈ C

theorem tube_trapped {d₁ d₂ : ℝ} {B₁ B₂ : BusemannField} {ω : Environment}
    (h₁ : TubeGood d₁ B₁ ω) (h₂ : TubeGood d₂ B₂ ω)
    {C : Set LPP.Site} (hc : TubeConvex C) {t L U x : ℤ} (hx : x ∈ Icc L U)
    (hC : TubeEnvelopes C B₁ B₂ ω t L U) {z : LPP.Site}
    (hL : Northwest z (rayAt (actualTiltState B₁ ω) (-(site L t)) z))
    (hU : Northwest (rayAt (actualTiltState B₂ ω) (-(site U t)) z) z) :
    TubeTrapped C ω (-(site x t)) z := by
  intro p hp k hk
  have hlen := p.length_eq
  have ht := layer_mono p.le
  rw [layer_neg_site] at ht hlen
  have h₀ (i : ℤ) : LPP.layer (-(site i t)) ≤ LPP.layer z := by rwa [layer_neg_site]
  have h₃ := layer_rayAt h₁.update (h₀ L)
  have h₄ := layer_rayAt h₂.update (h₀ U)
  obtain ⟨pl,hpl,epl⟩ := h₁.rayAt_path (-(site L t)) z
  obtain ⟨pu,hpu,epu⟩ := h₂.rayAt_path (-(site U t)) z
  have hu : k ≤ pu.length := by
    have hh := pu.length_eq
    rw [layer_neg_site,h₄] at hh
    omega
  have hl : k ≤ pl.length := by
    have hh := pl.length_eq
    rw [layer_neg_site,h₃] at hh
    omega
  have le₁ := geodesic_fst_order h₁.unique pu p hpu hp (by simp) h₄
    (show -U ≤ -x from neg_le_neg hx.2) hU.1 k hu
  have le₂ := geodesic_fst_order h₁.unique p pl hp hpl (by simp) h₃.symm
    (show -x ≤ -L from neg_le_neg hx.1) hL.1 k hk
  refine hc.between ?_ ?_ le₁ le₂ ?_ ?_
  · rw [pathVertex_layer pu k hu,pathVertex_layer p k hk,layer_neg_site,layer_neg_site]
  · rw [pathVertex_layer pl k hl,pathVertex_layer p k hk,layer_neg_site,layer_neg_site]
  · rw [epu k (by rw [layer_neg_site]; omega)]
    exact hC.2.ray_mem k
  · rw [epl k (by rw [layer_neg_site]; omega)]
    exact hC.1.ray_mem k

theorem tube_eventual_trapped {d₁ e d₂ : ℝ} {B₁ B₂ : BusemannField} {ω : Environment}
    (h₁ : TubeGood d₁ B₁ ω) (h₂ : TubeGood d₂ B₂ ω) (hd : d₁ < e) (he : e < d₂)
    {C : Set LPP.Site} (hc : TubeConvex C) {t L U x : ℤ} (hx : x ∈ Icc L U)
    (hC : TubeEnvelopes C B₁ B₂ ω t L U)
    {z : ℕ → LPP.Site} (hz : InDirection (uniformContact e) z) :
    ∀ᶠ n in atTop, TubeTrapped C ω (-(site x t)) (z n) := by
  filter_upwards [tube_eventual_bracket h₁ h₂ hd he (-(site L t)) (-(site U t)) hz]
    with n hn
  exact tube_trapped h₁ h₂ hc hx hC hn.1 hn.2

/-- Agreement of weights on the tube gives equality of the maximal
values and a common optimizer. No equality is required off the tube. -/
theorem tube_common_optimizer {C : Set LPP.Site} {ω η : Environment}
    (hw : EqOn ω η C) {a z : LPP.Site} (ha : a ≤ z)
    (hω : TubeTrapped C ω a z) (hη : TubeTrapped C η a z) :
    passageTo ω a z = passageTo η a z ∧
    ∃ p : LPP.Path a z, p.IsGeodesic ω ∧ p.IsGeodesic η := by
  obtain ⟨p,hp⟩ := exists_geodesic ω ha
  obtain ⟨q,hq⟩ := exists_geodesic η ha
  have ep := departure_eq_on_tube hw p (fun k hk => hω p hp k hk.le)
  have eq := departure_eq_on_tube hw q (fun k hk => hη q hq k hk.le)
  have he : passage ω ha = passage η ha := le_antisymm
    (hp.symm.trans_le (ep.trans_le (p.departure_le η)))
    (hq.symm.trans_le (eq.symm.trans_le (q.departure_le ω)))
  refine ⟨by rw [passageTo,passageTo,dite_eq_left ha,dite_eq_left ha,he],p,hp,?_⟩
  exact ep.symm.trans (hp.trans he)

#print axioms TubeGood.rayAt_fraction
#print axioms tube_eventual_bracket
#print axioms tube_trapped
#print axioms tube_eventual_trapped
#print axioms tube_common_optimizer
end KpzJumpAudit.FiniteLPP
