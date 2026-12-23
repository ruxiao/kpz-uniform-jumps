import JumpPairCluster

set_option maxHeartbeats 1700000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def signedDirection (r : ℝ) : InteriorDirection :=
  ⟨uniformContact (-r),uniform_contact_interior (-r)⟩

theorem signedDirection_continuous : Continuous signedDirection :=
  (uniformContact_continuous.comp continuous_id.neg).subtype_mk _

theorem signedDirection_slope (v : InteriorDirection) :
    signedDirection (increasingSlope v) = v := Subtype.ext (increasingSlope_contact v)

theorem slope_signedDirection (r : ℝ) : increasingSlope (signedDirection r) = r := by
  change -OrderDual.ofDual (uniformSlopeIso (uniformSlopeIso.symm (OrderDual.toDual (-r)))) = r
  rw [uniformSlopeIso.apply_symm_apply]
  exact neg_neg r

theorem signed_continuousAt_iff (f : ℝ → ℝ) (v : InteriorDirection) :
    ContinuousAt (fun w => f (increasingSlope w)) v ↔ ContinuousAt f (increasingSlope v) := by
  refine ⟨?_,fun h => h.comp increasingSlope_continuous.continuousAt⟩
  intro h
  have h' : ContinuousAt (fun w => f (increasingSlope w)) (signedDirection (increasingSlope v)) :=
    by rwa [signedDirection_slope]
  have hh := h'.comp signedDirection_continuous.continuousAt
  simpa only [Function.comp_def,slope_signedDirection] using hh

theorem signed_leftLim (f : ℝ → ℝ) (hf : LocalJumpStep f) (v : InteriorDirection) :
    Function.leftLim (fun w => f (increasingSlope w)) v =
      Function.leftLim f (increasingSlope v) := by
  have ht : Tendsto increasingSlope (𝓝[<] v) (𝓝[<] increasingSlope v) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨increasingSlope_continuous.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact increasingSlope_strictMono hw
  obtain ⟨c,hc⟩ := hf.left (increasingSlope v)
  have he : Tendsto f (𝓝[<] increasingSlope v) (𝓝 c) :=
    tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm)
  exact (leftLim_eq_of_tendsto (he.comp ht)).trans (leftLim_eq_of_tendsto he).symm

/-- The samplewise jump theorem for a direction-indexed field.
The direction interval is open. The finite bound is local in the
direction variable and may depend on the two lattice sites. -/
structure PairJumpSample (G : InteriorDirection → BusemannField) (ω : Environment) : Prop where
  steps : ∀ x y, DirectionJumpStep (fun v => G v ω x y)
  identities : ∀ v, PairIdentities (G v) ω
  exceptional : ∀ x y (a b : InteriorDirection),
    {v ∈ Icc a b | ¬PairLimitAt ω x y v.val (G v ω x y)}.Finite
  countable : {v : InteriorDirection | ∃ x y, ¬PairLimitAt ω x y v.val (G v ω x y)}.Countable
  cluster : ∀ x y (v : InteriorDirection),
    PairClusterAt ω x y v.val (G v ω x y) (Ioi v.val) ∧
    PairClusterAt ω x y v.val (Function.leftLim (fun w => G w ω x y) v) (Iio v.val)
  northwest : ∀ x y, Northwest x y → ∀ v : InteriorDirection,
    (∃ c, PairLimitAt ω x y v.val c) ↔ ContinuousAt (fun w => G w ω x y) v
  simultaneous : ∀ v : InteriorDirection, (∀ x y, PairLimitAt ω x y v.val (G v ω x y)) ↔
    (∀ x y, ContinuousAt (fun w => G w ω x y) v)

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

theorem directionRight_exceptional_countable : ∀ᵐ ω ∂iid uniformWeights,
    {v : InteriorDirection | ∃ x y,
      ¬PairLimitAt ω x y v.val (F.directionRight v ω x y)}.Countable := by
  filter_upwards [F.pairVersion_exceptional_finite] with ω h
  let S := fun x y (n : ℕ) => {r ∈ Icc (-(n:ℝ)) n |
    ¬PairLimitAt ω x y (uniformContact (-r)) (F.pairVersion true r ω x y)}
  have hc : (⋃ x, ⋃ y, ⋃ n, S x y n).Countable :=
    countable_iUnion fun x => countable_iUnion fun y => countable_iUnion fun n =>
      (h x y _ _).countable
  apply (hc.preimage increasingSlope_strictMono.injective).mono
  rintro v ⟨x,y,hbad⟩
  obtain ⟨n,hn⟩ := exists_nat_gt |increasingSlope v|
  apply mem_iUnion.mpr
  refine ⟨x,mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨n,abs_le.mp hn.le,?_⟩⟩⟩
  change ¬PairLimitAt ω x y (uniformContact (orientedSlope true (increasingSlope v))) _
  rw [increasingSlope_contact]
  exact hbad

theorem directionRight_sample :
    ∀ᵐ ω ∂iid uniformWeights, PairJumpSample F.directionRight ω := by
  filter_upwards [F.directionRight_all,F.directionRight_exceptional_finite,
    F.directionRight_exceptional_countable,F.pairVersion_cluster,F.pairVersion_NW_iff,
    F.pairVersion_step true,F.pairVersion_NW_limits] with ω h hf hc hcl hn hs hl
  have hcl' (x y : LPP.Site) (v : InteriorDirection) :
      PairClusterAt ω x y v.val (F.directionRight v ω x y) (Ioi v.val) ∧
      PairClusterAt ω x y v.val
        (Function.leftLim (fun w => F.directionRight w ω x y) v) (Iio v.val) := by
    have hh := hcl x y (increasingSlope v)
    dsimp only at hh
    rw [show uniformContact (-increasingSlope v) = v.val from increasingSlope_contact v] at hh
    unfold directionRight
    rw [signed_leftLim _ (hs x y)]
    exact hh
  refine ⟨h.1,h.2,hf,hc,hcl',?_,?_⟩
  · intro x y hxy v
    have hh := hn x y hxy (increasingSlope v)
    rw [show uniformContact (-increasingSlope v) = v.val from increasingSlope_contact v] at hh
    exact hh.trans (signed_continuousAt_iff _ v).symm
  · intro v
    constructor
    · intro ha x y
      have ht := ha x y
      obtain ⟨hr,hl'⟩ := hcl x y (increasingSlope v)
      rw [show uniformContact (-increasingSlope v) = v.val from increasingSlope_contact v] at hr hl'
      exact (signed_continuousAt_iff _ v).mpr ((step_cont_iff_left (hs x y) _).mpr
        ((hl'.eq_of_limit ht).trans (hr.eq_of_limit ht).symm))
    · intro ha x y
      have hNW (i j : LPP.Site) (hij : Northwest i j) :
          PairLimitAt ω i j v.val (F.directionRight v ω i j) := by
        have ht := hl i j hij (increasingSlope v) ((signed_continuousAt_iff _ v).mp (ha i j))
        rw [show uniformContact (-increasingSlope v) = v.val from increasingSlope_contact v] at ht
        exact ht
      let c : LPP.Site := (max x.1 y.1,min x.2 y.2)
      have hx : Northwest x c := ⟨le_max_left _ _,min_le_left _ _⟩
      have hy : Northwest y c := ⟨le_max_right _ _,min_le_right _ _⟩
      intro z hz
      have hh := (hNW x c hx z hz).sub (hNW y c hy z hz)
      rw [←sub_eq_of_eq_add ((h.2 v).cocycle x y c).symm]
      exact hh.congr (fun _ => by ring)

/-- The two jointly measurable modifications agree with the genuine
field at each deterministic parameter. The two step-path statements and
all samplewise conclusions hold on the same probability-one event. -/
theorem pair_jump_theorem :
    (Measurable fun p : Environment × ℝ => F.slopeRight p.2 p.1) ∧
    (Measurable fun p : Environment × InteriorDirection => F.directionRight p.2 p.1) ∧
    (∀ d, BusemannLimit uniformWeights (uniformContact d) (F.slopeRight d) ∧
      F.slopeRight d =ᵐ[iid uniformWeights] F.B d ∧
      ∀ᵐ ω ∂iid uniformWeights, ∀ x y, ContinuousAt (fun t => F.slopeRight t ω x y) d) ∧
    (∀ v : InteriorDirection, BusemannLimit uniformWeights v.val (F.directionRight v) ∧
      F.directionRight v =ᵐ[iid uniformWeights] F.B (deriv (simplex uniformWeights) v.val) ∧
      ∀ᵐ ω ∂iid uniformWeights, ∀ x y, ContinuousAt (fun w => F.directionRight w ω x y) v) ∧
    ∀ᵐ ω ∂iid uniformWeights, PairJumpSample F.directionRight ω ∧
      (∀ x y, LocalJumpStep (fun d => F.slopeRight d ω x y)) ∧
      ∀ d, PairIdentities (F.slopeRight d) ω := by
  exact ⟨F.pairVersion_measurable false,F.directionRight_measurable,
    fun d => ⟨F.pairVersion_limit false d,F.pairVersion_eq false d,
      F.pairVersion_continuousAt false d⟩,
    fun v => ⟨F.directionRight_limit v,F.directionRight_eq v,F.directionRight_continuousAt v⟩,
    F.directionRight_sample.and F.slopeRight_all⟩

#print axioms signed_leftLim
#print axioms directionRight_exceptional_countable
#print axioms directionRight_sample
#print axioms pair_jump_theorem
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
