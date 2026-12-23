import JumpPairModification

set_option maxHeartbeats 1300000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

abbrev InteriorDirection := ↥(Ioo (0:ℝ) 1)

/-- The increasing coordinate on directions is minus the derivative
of the Uniform shape. -/
def increasingSlope (v : InteriorDirection) : ℝ := -OrderDual.ofDual (uniformSlopeIso v)

theorem increasingSlope_continuous : Continuous increasingSlope := by
  have hc : Continuous (fun v : InteriorDirection => OrderDual.ofDual (uniformSlopeIso v)) :=
    (show Continuous (fun z : ℝᵒᵈ => OrderDual.ofDual z) from continuous_id).comp
      uniformSlopeIso.continuous
  exact hc.neg

theorem increasingSlope_strictMono : StrictMono increasingSlope := by
  intro u v h
  exact neg_lt_neg (show OrderDual.ofDual (uniformSlopeIso v) <
    OrderDual.ofDual (uniformSlopeIso u) from uniformSlopeIso.strictMono h)

theorem increasingSlope_contact (v : InteriorDirection) :
    uniformContact (orientedSlope true (increasingSlope v)) = v.val := by
  change uniformContact (-(-OrderDual.ofDual (uniformSlopeIso v))) = v.val
  rw [neg_neg]
  exact congrArg Subtype.val (uniformSlopeIso.symm_apply_apply v)

/-- On every compact interval contained in the open interval of
directions, a sample path has only finitely many jumps. -/
structure DirectionJumpStep (f : InteriorDirection → ℝ) : Prop where
  finite : ∀ a b, (f '' Icc a b).Finite
  right : ∀ v, ∀ᶠ w in 𝓝[≥] v, f w = f v
  left : ∀ v, ∃ c, ∀ᶠ w in 𝓝[<] v, f w = c
  jumps : ∀ a b, {v ∈ Icc a b | ¬ContinuousAt f v}.Finite

theorem DirectionJumpStep.right_cont {f : InteriorDirection → ℝ}
    (h : DirectionJumpStep f) (v : InteriorDirection) : ContinuousWithinAt f (Ici v) v :=
  tendsto_const_nhds.congr' ((h.right v).mono fun _ hy => hy.symm)

theorem direction_step {f : ℝ → ℝ} (h : LocalJumpStep f) :
    DirectionJumpStep (fun v => f (increasingSlope v)) := by
  have hm := increasingSlope_strictMono
  have hc := increasingSlope_continuous
  constructor
  · intro a b
    apply (h.finite (increasingSlope a) (increasingSlope b)).subset
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,⟨hm.monotone hv.1,hm.monotone hv.2⟩,rfl⟩
  · intro v
    have ht : Tendsto increasingSlope (𝓝[≥] v) (𝓝[≥] increasingSlope v) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hm.monotone hw
    exact ht.eventually (h.right _)
  · intro v
    have ht : Tendsto increasingSlope (𝓝[<] v) (𝓝[<] increasingSlope v) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hm hw
    obtain ⟨c,hc'⟩ := h.left (increasingSlope v)
    exact ⟨c,ht.eventually hc'⟩
  · intro a b
    apply Set.Finite.of_injOn (f := increasingSlope) _ hm.injective.injOn
      (h.jumps (increasingSlope a) (increasingSlope b))
    rintro v ⟨hv,hn⟩
    exact ⟨⟨hm.monotone hv.1,hm.monotone hv.2⟩,fun hh => hn (hh.comp hc.continuousAt)⟩

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

/-- Right-continuous when the slope d increases. -/
def slopeRight (d : ℝ) : BusemannField := F.pairVersion false d

/-- Right-continuous when the direction v increases. Thus this uses
the left limit in the original slope coordinate. -/
def directionRight (v : InteriorDirection) : BusemannField :=
  F.pairVersion true (increasingSlope v)

theorem directionRight_measurable :
    Measurable fun p : Environment × InteriorDirection => F.directionRight p.2 p.1 :=
  (F.pairVersion_measurable true).comp
    (measurable_fst.prodMk (increasingSlope_continuous.measurable.comp measurable_snd))

theorem directionRight_limit (v : InteriorDirection) :
    BusemannLimit uniformWeights v.val (F.directionRight v) := by
  have h := F.pairVersion_limit true (increasingSlope v)
  rw [increasingSlope_contact] at h
  exact h

theorem directionRight_eq (v : InteriorDirection) :
    F.directionRight v =ᵐ[iid uniformWeights] F.B (deriv (simplex uniformWeights) v.val) := by
  have h := F.pairVersion_eq true (increasingSlope v)
  have he : orientedSlope true (increasingSlope v) =
      deriv (simplex uniformWeights) v.val := neg_neg _
  rwa [he] at h

theorem directionRight_continuousAt (v : InteriorDirection) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ x y, ContinuousAt (fun w => F.directionRight w ω x y) v := by
  filter_upwards [F.pairVersion_continuousAt true (increasingSlope v)] with ω h x y
  exact (h x y).comp increasingSlope_continuous.continuousAt

theorem directionRight_all : ∀ᵐ ω ∂iid uniformWeights,
    (∀ x y, DirectionJumpStep (fun v => F.directionRight v ω x y)) ∧
    ∀ v, PairIdentities (F.directionRight v) ω := by
  filter_upwards [F.pairVersion_all true] with ω h
  exact ⟨fun x y => direction_step (h.1 x y),fun v => (h.2 (increasingSlope v)).1⟩

theorem slopeRight_all : ∀ᵐ ω ∂iid uniformWeights,
    (∀ x y, LocalJumpStep (fun d => F.slopeRight d ω x y)) ∧
    ∀ d, PairIdentities (F.slopeRight d) ω := by
  filter_upwards [F.pairVersion_all false] with ω h
  exact ⟨h.1,fun d => (h.2 d).1⟩

#print axioms DirectionJumpStep.right_cont
#print axioms direction_step
#print axioms directionRight_measurable
#print axioms directionRight_limit
#print axioms directionRight_eq
#print axioms directionRight_continuousAt
#print axioms directionRight_all
#print axioms slopeRight_all
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
