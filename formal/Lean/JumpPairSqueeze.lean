import JumpPairDirection

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- A samplewise statement about every sequence approaching a direction. -/
def PairLimitAt (ω : Environment) (x y : LPP.Site) (v b : ℝ) : Prop :=
  ∀ z : ℕ → LPP.Site, InDirection v z →
    Tendsto (fun n => passageTo ω x (z n) - passageTo ω y (z n)) atTop (𝓝 b)

theorem direction_layer_fraction {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1)
    {z : ℕ → LPP.Site} (h : InDirection v z) :
    Tendsto (fun n => LPP.layer (z n)) atTop atTop ∧
    Tendsto (fun n => stepFraction (z n)) atTop (𝓝 v) := by
  have he : ∀ᶠ n in atTop, lengthOne (z n) = (LPP.layer (z n) : ℝ) := by
    filter_upwards [h.eventually_le hv 0] with n hn
    simp only [lengthOne, LPP.layer, Int.cast_add, abs_of_nonneg
      (by exact_mod_cast (show 0 ≤ (z n).1 from hn.1) : 0 ≤ ((z n).1:ℝ)), abs_of_nonneg
      (by exact_mod_cast (show 0 ≤ (z n).2 from hn.2) : 0 ≤ ((z n).2:ℝ))]
  refine ⟨(tendsto_intCast_atTop_iff (R := ℝ)).mp (h.1.congr' he),h.2.fst_nhds.congr' ?_⟩
  filter_upwards [he] with n hn
  simp only [stepFraction, hn]

theorem ordered_direction_passage (ω : Environment) {x y : LPP.Site} (hxy : Northwest x y)
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) (hvw : v < w)
    {z u : ℕ → LPP.Site} (hz : InDirection v z) (hu : InDirection w u)
    (he : ∀ᶠ n in atTop, LPP.layer (z n) = LPP.layer (u n)) :
    ∀ᶠ n in atTop, passageTo ω x (u n) - passageTo ω y (u n) ≤
      passageTo ω x (z n) - passageTo ω y (z n) := by
  obtain ⟨lh,fh⟩ := direction_layer_fraction hv hz
  have fw := (direction_layer_fraction hw hu).2
  filter_upwards [he,lh.eventually (eventually_gt_atTop 0),fh.eventually_lt fw hvw,
    hz.eventually_le hv y,hu.eventually_le hw x] with n hl hp hfr hy hx
  exact passage_difference_antitone ω hxy (northwest_layer hl hp hfr.le) hx hy

/-- At an intermediate direction the two comparison sequences are
placed on the actual target layers, even for a nonmonotone sequence. -/
theorem pairLimit_squeeze (ω : Environment) {x y : LPP.Site} (hxy : Northwest x y)
    {v₁ v v₂ b : ℝ} (hv₁ : v₁ ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hv₂ : v₂ ∈ Ioo (0:ℝ) 1) (h₁ : v₁ < v) (h₂ : v < v₂)
    (hl : PairLimitAt ω x y v₁ b) (hr : PairLimitAt ω x y v₂ b) :
    PairLimitAt ω x y v b := by
  intro z hz
  let k := fun n => (LPP.layer (z n)).toNat
  have ht := (direction_layer_fraction hv hz).1
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (m:ℤ))] with n hn
    dsimp only [k]
    omega
  have hd (w : ℝ) (hw : w ∈ Ioo (0:ℝ) 1) :
      InDirection w (fun n => layerTarget w (k n)) :=
    ⟨(layerTarget_direction w hw).1.comp hk,(layerTarget_direction w hw).2.comp hk⟩
  have he (w : ℝ) : ∀ᶠ n in atTop, LPP.layer (layerTarget w (k n)) = LPP.layer (z n) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    simp only [layerTarget, layer_site, k, Int.toNat_of_nonneg hn]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr _ (hd _ hv₂)) (hl _ (hd _ hv₁))
    (ordered_direction_passage ω hxy hv hv₂ h₂ hz (hd _ hv₂) ((he _).mono fun _ h => h.symm))
    (ordered_direction_passage ω hxy hv₁ hv h₁ (hd _ hv₁) hz (he _))

theorem signed_contact_strictMono : StrictMono (fun r : ℝ => uniformContact (-r)) := by
  intro u v h
  exact uniformSlopeIso.symm.strictMono (show OrderDual.toDual (-u) < OrderDual.toDual (-v)
    from neg_lt_neg h)

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

/-- One event suffices for all northwest pairs and all continuity
directions. The countable tests are rational in the signed slope. -/
theorem pairVersion_NW_limits : ∀ᵐ ω ∂iid uniformWeights, ∀ x y, Northwest x y → ∀ r,
    ContinuousAt (fun t => F.pairVersion true t ω x y) r →
    PairLimitAt ω x y (uniformContact (-r)) (F.pairVersion true r ω x y) := by
  have hr : ∀ᵐ ω ∂iid uniformWeights, ∀ q : ℚ, ∀ x y,
      PairLimitAt ω x y (uniformContact (-(q:ℝ))) (F.pairVersion true q ω x y) :=
    ae_all_iff.mpr fun q => F.pairVersion_limit true q
  filter_upwards [hr,F.pairVersion_step true] with ω hq hs x y hxy r hc
  have he : {t | F.pairVersion true t ω x y = F.pairVersion true r ω x y} ∈ 𝓝 r :=
    (hs x y).locally_constant hc
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn ha
  obtain ⟨q,hq',hq''⟩ := exists_rat_btwn hb
  apply pairLimit_squeeze ω hxy (uniform_contact_interior (-(p:ℝ))) (uniform_contact_interior (-r))
    (uniform_contact_interior (-(q:ℝ))) (signed_contact_strictMono hp') (signed_contact_strictMono hq')
  · have hpe : F.pairVersion true p ω x y = F.pairVersion true r ω x y :=
      hab ⟨hp,hp'.trans hb⟩
    rw [←hpe]
    exact hq p x y
  · have hqe : F.pairVersion true q ω x y = F.pairVersion true r ω x y :=
      hab ⟨ha.trans hq',hq''⟩
    rw [←hqe]
    exact hq q x y

/-- The common southeast corner works for every pair, including
comparable endpoints. Only two locally finite jump sets are needed. -/
theorem pairVersion_exceptional_finite : ∀ᵐ ω ∂iid uniformWeights, ∀ x y a b,
    {r ∈ Icc a b | ¬PairLimitAt ω x y (uniformContact (-r))
      (F.pairVersion true r ω x y)}.Finite := by
  filter_upwards [F.pairVersion_NW_limits,F.pairVersion_all true] with ω hlim h x y a b
  let c : LPP.Site := (max x.1 y.1,min x.2 y.2)
  have hx : Northwest x c := ⟨le_max_left _ _,min_le_left _ _⟩
  have hy : Northwest y c := ⟨le_max_right _ _,min_le_right _ _⟩
  apply (((h.1 x c).jumps a b).union ((h.1 y c).jumps a b)).subset
  rintro r ⟨hr,hfail⟩
  by_contra hh
  have h₁ : ContinuousAt (fun t => F.pairVersion true t ω x c) r :=
    by_contra fun hn => hh (Or.inl ⟨hr,hn⟩)
  have h₂ : ContinuousAt (fun t => F.pairVersion true t ω y c) r :=
    by_contra fun hn => hh (Or.inr ⟨hr,hn⟩)
  apply hfail
  intro z hz
  have hh' := (hlim x c hx r h₁ z hz).sub (hlim y c hy r h₂ z hz)
  rw [←sub_eq_of_eq_add ((h.2 r).1.cocycle x y c).symm]
  exact hh'.congr (fun _ => by ring)

theorem directionRight_exceptional_finite : ∀ᵐ ω ∂iid uniformWeights, ∀ x y a b,
    {v ∈ Icc a b | ¬PairLimitAt ω x y v.val (F.directionRight v ω x y)}.Finite := by
  filter_upwards [F.pairVersion_exceptional_finite] with ω h x y a b
  have hm := increasingSlope_strictMono
  apply Set.Finite.of_injOn (f := increasingSlope) _ hm.injective.injOn
    (h x y (increasingSlope a) (increasingSlope b))
  rintro v ⟨hv,hfail⟩
  refine ⟨⟨hm.monotone hv.1,hm.monotone hv.2⟩,?_⟩
  change ¬PairLimitAt ω x y (uniformContact (orientedSlope true (increasingSlope v))) _
  rw [increasingSlope_contact]
  exact hfail

#print axioms pairLimit_squeeze
#print axioms pairVersion_NW_limits
#print axioms pairVersion_exceptional_finite
#print axioms directionRight_exceptional_finite
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
