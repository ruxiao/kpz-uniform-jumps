import JumpPairSides

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem right_event_rat {r : ℝ} {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[≥] r, P t) :
    ∃ q : ℚ, r < (q:ℝ) ∧ P q := by
  have hs : {t | P t} ∈ 𝓝[>] r := (nhdsWithin_mono _ Ioi_subset_Ici_self) h
  obtain ⟨u,hu,hsu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show r < u from hu)
  exact ⟨q,hq,hsu ⟨hq,hq'⟩⟩

/-- Structural identities of the whole field at a single parameter. -/
structure PairIdentities (B : BusemannField) (ω : Environment) : Prop where
  cocycle : ∀ x y z, B ω x y + B ω y z = B ω x z
  recovery : ∀ x, min (B ω x (east x)) (B ω x (north x)) = ω x
  translate : ∀ x y z, B (LPP.translate z ω) x y = B ω (x+z) (y+z)

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

/-- A jointly measurable modification built from finitely many increments
for each pair of sites. The Boolean selects the parameter orientation. -/
def pairVersion (rev : Bool) (r : ℝ) : BusemannField :=
  fun ω x y => pairFromJ ω (fun z => F.JSide rev z ω r) x y

theorem pairVersion_measurable (rev : Bool) :
    Measurable fun p : Environment × ℝ => F.pairVersion rev p.2 p.1 := by
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y => ?_
  have hm : Measurable fun p : Environment × ℝ => (p.1,fun z => F.JSide rev z p.1 p.2) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr (F.JSide_measurable rev))
  exact (pairFromJ_continuous x y).measurable.comp hm

theorem pairVersion_eq (rev : Bool) (r : ℝ) :
    F.pairVersion rev r =ᵐ[iid uniformWeights] F.B (orientedSlope rev r) := by
  filter_upwards [F.JSide_eq rev r, F.pairFromJ_ae (orientedSlope rev r)] with ω hs h
  funext x y
  unfold pairVersion
  simp_rw [hs]
  exact h x y

theorem pairVersion_limit (rev : Bool) (r : ℝ) :
    BusemannLimit uniformWeights (uniformContact (orientedSlope rev r)) (F.pairVersion rev r) := by
  filter_upwards [F.limit (orientedSlope rev r), F.pairVersion_eq rev r] with ω hl he
  rw [he]
  exact hl

theorem pairVersion_continuousAt (rev : Bool) (r : ℝ) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ x y, ContinuousAt (fun t => F.pairVersion rev t ω x y) r := by
  filter_upwards [F.JSide_continuousAt rev r] with ω hc x y
  have h : ContinuousAt (fun t => (ω,fun z => F.JSide rev z ω t)) r :=
    continuousAt_const.prodMk_nhds (continuousAt_pi.mpr hc)
  exact (pairFromJ_continuous x y).continuousAt.comp h

theorem pairVersion_step (rev : Bool) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ x y, LocalJumpStep (fun r => F.pairVersion rev r ω x y) := by
  filter_upwards [F.JSide_step rev] with ω hs x y
  exact pairFromJ_step ω (fun z => F.JSide rev z ω) hs x y

theorem pairVersion_fixed (rev : Bool) (r : ℝ) :
    ∀ᵐ ω ∂iid uniformWeights, PairIdentities (F.pairVersion rev r) ω ∧
      ∀ x, F.pairVersion rev r ω x (x+(1,-1)) = F.JSide rev x ω r := by
  let d := orientedSlope rev r
  have ht : ∀ᵐ ω ∂iid uniformWeights, ∀ z x y,
      F.pairVersion rev r (LPP.translate z ω) x y = F.pairVersion rev r ω (x+z) (y+z) :=
    ae_all_iff.mpr fun z => actual_busemann_translate (uniform_contact_interior d)
      (F.pairVersion_limit rev r) z
  filter_upwards [actual_busemann_cocycle (uniform_contact_interior d) (F.pairVersion_limit rev r),
    ht, F.pairVersion_eq rev r, F.recovery_ae d, F.JSide_eq rev r] with ω hc htr he hr hj
  refine ⟨⟨hc,?_,fun x y z => htr z x y⟩,?_⟩
  · rw [he]
    exact hr
  · intro x
    rw [he,hj]
    rfl

/-- All identities hold on a common event for the continuum of parameters.
Only the countable rational identities use the fixed-direction limit. -/
theorem pairVersion_all (rev : Bool) :
    ∀ᵐ ω ∂iid uniformWeights,
      (∀ x y, LocalJumpStep (fun r => F.pairVersion rev r ω x y)) ∧
      ∀ r, PairIdentities (F.pairVersion rev r) ω ∧
        ∀ x, F.pairVersion rev r ω x (x+(1,-1)) = F.JSide rev x ω r := by
  have hrat : ∀ᵐ ω ∂iid uniformWeights, ∀ q : ℚ, PairIdentities (F.pairVersion rev q) ω ∧
      ∀ x, F.pairVersion rev q ω x (x+(1,-1)) = F.JSide rev x ω q :=
    ae_all_iff.mpr fun q => F.pairVersion_fixed rev q
  have htr : ∀ᵐ ω ∂iid uniformWeights, ∀ z x y,
      LocalJumpStep (fun r => F.pairVersion rev r (LPP.translate z ω) x y) :=
    ae_all_iff.mpr fun z => (iid_translate uniformWeights z).quasiMeasurePreserving.ae
      (F.pairVersion_step rev)
  filter_upwards [F.pairVersion_step rev,F.JSide_step rev,hrat,htr] with ω hs hj hq ht
  refine ⟨hs,?_⟩
  intro r
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x y z
    obtain ⟨q,_,h₁,h₂,h₃⟩ := right_event_rat
      (((hs x y).right r).and (((hs y z).right r).and ((hs x z).right r)))
    exact (congrArg₂ (· + ·) h₁ h₂).symm.trans (((hq q).1.cocycle x y z).trans h₃)
  · intro x
    obtain ⟨q,_,h₁,h₂⟩ := right_event_rat
      (((hs x (east x)).right r).and ((hs x (north x)).right r))
    exact (congrArg₂ min h₁ h₂).symm.trans ((hq q).1.recovery x)
  · intro x y z
    obtain ⟨q,_,h₁,h₂⟩ := right_event_rat
      (((ht z x y).right r).and ((hs (x+z) (y+z)).right r))
    exact h₁.symm.trans (((hq q).1.translate x y z).trans h₂)
  · intro x
    obtain ⟨q,_,h₁,h₂⟩ := right_event_rat
      (((hs x (x+(1,-1))).right r).and ((hj x).right r))
    exact h₁.symm.trans (((hq q).2 x).trans h₂)

#print axioms pairVersion_measurable
#print axioms pairVersion_eq
#print axioms pairVersion_limit
#print axioms pairVersion_continuousAt
#print axioms pairVersion_all
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
