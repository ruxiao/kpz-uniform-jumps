import JumpPairSqueeze

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- A one-sided cluster value witnessed by genuine point-to-point
passage differences, with every terminal on the prescribed side. -/
def PairClusterAt (ω : Environment) (x y : LPP.Site) (v b : ℝ) (s : Set ℝ) : Prop :=
  ∃ z : ℕ → LPP.Site, InDirection v z ∧ (∀ n, stepFraction (z n) ∈ s) ∧
    Tendsto (fun n => passageTo ω x (z n) - passageTo ω y (z n)) atTop (𝓝 b)

theorem PairClusterAt.eq_of_limit {ω : Environment} {x y : LPP.Site} {v b c : ℝ} {s : Set ℝ}
    (h : PairClusterAt ω x y v b s) (h' : PairLimitAt ω x y v c) : b = c := by
  obtain ⟨z,hz,_,ht⟩ := h
  exact tendsto_nhds_unique ht (h' z hz)

/-- Each nearby rational test is used at a single sufficiently large
layer. No uniform rate of convergence in the direction is used. -/
theorem cluster_from_rat (ω : Environment) (x y : LPP.Site) (v b : ℝ) (s : Set ℝ)
    (hs : IsOpen s)
    (H : ∀ ε : ℝ, 0 < ε → ∃ w ∈ Ioo (0:ℝ) 1, w ∈ s ∧
      (w,1-w) ∈ Metric.ball (v,1-v) ε ∧ PairLimitAt ω x y w b) :
    PairClusterAt ω x y v b s := by
  let e := fun n : ℕ => 1 / ((n:ℝ)+1)
  let a := fun z : LPP.Site => ((z.1:ℝ) / lengthOne z, (z.2:ℝ) / lengthOne z)
  let g := fun z : LPP.Site => passageTo ω x z - passageTo ω y z
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have Hn (n : ℕ) : ∃ z, (n:ℝ) ≤ lengthOne z ∧ stepFraction z ∈ s ∧
      dist (a z) (v,1-v) < e n ∧ dist (g z) b < e n := by
    have hpos : 0 < e n := by dsimp [e]; positivity
    obtain ⟨w,hw,hws,hb,hl⟩ := H (e n) hpos
    have hd := layerTarget_direction w hw
    have hdist := hd.2.eventually (Metric.isOpen_ball.mem_nhds hb)
    have hscore := (hl _ hd).eventually (Metric.ball_mem_nhds b hpos)
    have hside := (direction_layer_fraction hw hd).2.eventually (hs.mem_nhds hws)
    obtain ⟨k,hk,hwk,hdk,hsk⟩ :=
      ((hd.1.eventually (eventually_ge_atTop (n:ℝ))).and
        (hside.and (hdist.and hscore))).exists
    exact ⟨layerTarget w k,hk,hwk,hdk,hsk⟩
  choose z hz using Hn
  refine ⟨z,⟨tendsto_atTop_mono (fun n => (hz n).1) (tendsto_natCast_atTop_atTop (R:=ℝ)),?_⟩,
    fun n => (hz n).2.1,?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun _ => dist_nonneg) (fun n => (hz n).2.2.1.le))
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun _ => dist_nonneg) (fun n => (hz n).2.2.2.le))

theorem pair_cluster_sides {ω : Environment} {x y : LPP.Site} {f : ℝ → ℝ}
    (hs : LocalJumpStep f)
    (hr : ∀ q : ℚ, PairLimitAt ω x y (uniformContact (-(q:ℝ))) (f q)) (r : ℝ) :
    let v := uniformContact (-r)
    PairClusterAt ω x y v (f r) (Ioi v) ∧
    PairClusterAt ω x y v (Function.leftLim f r) (Iio v) := by
  let v := fun t : ℝ => uniformContact (-t)
  have hc : Continuous (fun t => (v t,1-v t)) := by
    have h : Continuous v := uniformContact_continuous.comp continuous_id.neg
    exact h.prodMk (continuous_const.sub h)
  constructor
  · apply cluster_from_rat _ _ _ _ _ _ isOpen_Ioi
    intro ε hε
    have hball := (hc.tendsto r).eventually (Metric.ball_mem_nhds (v r,1-v r) hε)
    obtain ⟨q,hq,he,hd⟩ := right_event_rat ((hs.right r).and (hball.filter_mono nhdsWithin_le_nhds))
    refine ⟨_,uniform_contact_interior (-(q:ℝ)),signed_contact_strictMono hq,hd,?_⟩
    rw [←he]
    exact hr q
  · apply cluster_from_rat _ _ _ _ _ _ isOpen_Iio
    intro ε hε
    have hball := (hc.tendsto r).eventually (Metric.ball_mem_nhds (v r,1-v r) hε)
    obtain ⟨c,hc'⟩ := hs.left r
    have hlim : Function.leftLim f r = c :=
      leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (hc'.mono fun _ h => h.symm))
    have hmem : {t | f t = c ∧ (v t,1-v t) ∈ Metric.ball (v r,1-v r) ε} ∈ 𝓝[<] r :=
      hc'.and (hball.filter_mono nhdsWithin_le_nhds)
    obtain ⟨u,hu,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hmem
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show u < r from hu)
    obtain ⟨he,hd⟩ := hsub (show (q:ℝ) ∈ Ioo u r from ⟨hq,hq'⟩)
    refine ⟨_,uniform_contact_interior (-(q:ℝ)),signed_contact_strictMono hq',hd,?_⟩
    rw [hlim,←he]
    exact hr q

theorem step_cont_iff_left {f : ℝ → ℝ} (h : LocalJumpStep f) (r : ℝ) :
    ContinuousAt f r ↔ Function.leftLim f r = f r := by
  refine ⟨fun hf => (hf.continuousWithinAt (s:=Iic r)).leftLim_eq,?_⟩
  intro he
  obtain ⟨c,hc⟩ := h.left r
  have hlim : Function.leftLim f r = c :=
    leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm))
  rw [continuousAt_iff_continuous_left_right,←continuousWithinAt_Iio_iff_Iic]
  exact ⟨tendsto_const_nhds.congr' (hc.mono fun _ h' => he.symm.trans (hlim.trans h'.symm)),
    h.right_cont r⟩

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

theorem pairVersion_cluster : ∀ᵐ ω ∂iid uniformWeights, ∀ x y r,
    let f := fun t => F.pairVersion true t ω x y
    let v := uniformContact (-r)
    PairClusterAt ω x y v (f r) (Ioi v) ∧
    PairClusterAt ω x y v (Function.leftLim f r) (Iio v) := by
  have hr : ∀ᵐ ω ∂iid uniformWeights, ∀ q : ℚ, ∀ x y,
      PairLimitAt ω x y (uniformContact (-(q:ℝ))) (F.pairVersion true q ω x y) :=
    ae_all_iff.mpr fun q => F.pairVersion_limit true q
  filter_upwards [F.pairVersion_step true,hr] with ω hs hq x y r
  exact pair_cluster_sides (hs x y) (fun q => hq q x y) r

/-- On the common event, every jump obstructs a universal directional
limit. For northwest pairs this exactly characterizes the obstruction. -/
theorem pairVersion_NW_iff : ∀ᵐ ω ∂iid uniformWeights, ∀ x y, Northwest x y → ∀ r,
    (∃ c, PairLimitAt ω x y (uniformContact (-r)) c) ↔
      ContinuousAt (fun t => F.pairVersion true t ω x y) r := by
  filter_upwards [F.pairVersion_step true,F.pairVersion_cluster,F.pairVersion_NW_limits]
    with ω hs hc hl x y hxy r
  constructor
  · rintro ⟨c,ht⟩
    obtain ⟨h₁,h₂⟩ := hc x y r
    exact (step_cont_iff_left (hs x y) r).mpr
      ((h₂.eq_of_limit ht).trans (h₁.eq_of_limit ht).symm)
  · exact fun h => ⟨_,hl x y hxy r h⟩

#print axioms cluster_from_rat
#print axioms pair_cluster_sides
#print axioms pairVersion_cluster
#print axioms pairVersion_NW_iff
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
