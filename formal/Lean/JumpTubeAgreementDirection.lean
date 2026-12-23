import JumpTubeAgreementGeometry

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- The envelope condition only tests the given deterministic tube
along one actual trace, from its starting site through all past layers. -/
def TraceInTube (C : Set LPP.Site) (B : BusemannField) (ω : Environment) (t x : ℤ) : Prop :=
  ∀ k : ℕ, -(site (backTrace (fun u => H u (actualTiltState B ω)) k t x) (t-k)) ∈ C

theorem tube_east (x t : ℤ) : east (-(site x t)) = -(site (x-1) (t-1)) := by
  ext <;> simp only [east,site,Prod.fst_neg,Prod.snd_neg] <;> omega

theorem tube_north (x t : ℤ) : north (-(site x t)) = -(site x (t-1)) := by
  ext <;> simp only [north,site,Prod.fst_neg,Prod.snd_neg]; omega

theorem nextSite_eq_rowParent (s : State) (t x : ℤ) :
    nextSite s (-(site x t)) = -(site (rowParent (H (t-1) s) x) (t-1)) := by
  unfold nextSite rowParent H increment
  rw [tube_east,tube_north]
  split_ifs <;> first | rfl | linarith

/-- The tie rule agrees with the historical repository's recovering ray. -/
theorem tube_ray_eq (s : State) (t x : ℤ) (n : ℕ) :
    ray s (-(site x t)) n =
      -(site (backTrace (fun u => H u s) n t x) (t-n)) := by
  induction n generalizing x t with
  | zero => simp [ray,backTrace]
  | succ n ih =>
    rw [show ray s (-(site x t)) (n+1) = ray s (nextSite s (-(site x t))) n from
      Function.iterate_succ_apply _ _ _,nextSite_eq_rowParent,ih,backTrace]
    rw [show t-1-(n:ℤ) = t-↑(n+1:ℕ) by omega]

theorem TraceInTube.ray_mem {C : Set LPP.Site} {B : BusemannField} {ω : Environment}
    {t x : ℤ} (h : TraceInTube C B ω t x) (n : ℕ) :
    ray (actualTiltState B ω) (-(site x t)) n ∈ C := by
  rw [tube_ray_eq]
  exact h n

theorem tube_contacts_singleton (d : ℝ) :
    simplexContacts uniformWeights (LPP.Shape.slope uniformWeights (label uniformWeights d)) =
      {uniformContact d} := by
  rw [slope_label uniform_conditionB]
  obtain ⟨x,_,hu⟩ := uniform_contact_unique d
  have hc := uniformContact_spec d
  ext v
  constructor
  · rintro ⟨hv,he⟩
    exact (hu _ ⟨hv,by unfold shapeDeficit; linarith only [he]⟩).trans (hu _ hc).symm
  · rintro (rfl : v = uniformContact d)
    refine ⟨hc.1,?_⟩
    have he := hc.2
    unfold shapeDeficit at he
    linarith only [he]

/-- A single-environment good set. The second array in the comparison
need not be independent of the first. -/
structure TubeGood (d : ℝ) (B : BusemannField) (ω : Environment) : Prop where
  unique : TubeUnique ω
  update : ∀ x, Update x (actualTiltState B ω)
  untied : ∀ t x, H t (actualTiltState B ω) x ≠ H t (actualTiltState B ω) (x-1)
  direction : ∀ a, Tendsto (fun k => stepFraction (ray (actualTiltState B ω) a k))
    atTop (𝓝 (uniformContact d))
  cocycle : ∀ x y z, B ω x y + B ω y z = B ω x z
  limit : ∀ x y, Tendsto (fun n => passageTo ω x (layerTarget (uniformContact d) n) -
    passageTo ω y (layerTarget (uniformContact d) n)) atTop (𝓝 (B ω x y))

theorem tubeGood_ae {d : ℝ} {B : BusemannField}
    (hB : BusemannLimit uniformWeights (uniformContact d) B) :
    ∀ᵐ ω ∂iid uniformWeights, TubeGood d B ω := by
  let p := label uniformWeights d
  have hp := mean_lt_label uniform_conditionB d
  obtain ⟨_,_,h⟩ := directional_field uniform_conditionB hp le_rfl
  obtain ⟨ν,B',hν,_,_,_,hd,hl,hr,_⟩ := h p ⟨le_rfl,le_rfl⟩
  have hc : uniformContact d ∈ simplexContacts uniformWeights (LPP.Shape.slope uniformWeights p) := by
    rw [tube_contacts_singleton]
    exact mem_singleton _
  have hpv := actualTiltState_preserving hν hr
  have hv := uniform_contact_interior d
  have ht := hpv.quasiMeasurePreserving.ae (stationary_profile_no_tie
    (conditionB_no_atom uniform_conditionB) hν hv (hl.mono fun _ hh => hh _ hc))
  filter_upwards [LPP.LowerTail.ae_unique_geodesic uniform_conditionB,hB,
    hB.unique (hr.limit hc) hv,actual_busemann_cocycle hv hB,
    hpv.quasiMeasurePreserving.ae hd,ht] with ω hu hω he hb hs ht'
  have he' : actualTiltState B ω = actualTiltState B' ω := by
    unfold actualTiltState
    rw [he]
  refine ⟨hu,he'.symm ▸ hs.1,he'.symm ▸ ht',?_,hb,
    fun x y => hω x y _ (layerTarget_direction _ hv)⟩
  intro a
  rw [he']
  have hh := (fraction_contact uniformWeights p).comp
    (hs.ray_tendsto uniform_conditionB hp a)
  rw [tube_contacts_singleton,nhdsSet_singleton] at hh
  exact hh

theorem TubeGood.untied_site {d : ℝ} {B : BusemannField} {ω : Environment}
    (h : TubeGood d B ω) (a : LPP.Site) :
    height (actualTiltState B ω) (east a) ≠ height (actualTiltState B ω) (north a) := by
  let t := -LPP.layer a
  let x := -a.1
  have he : a = -(site x t) := by
    ext <;> simp only [x,t,LPP.layer,site,Prod.fst_neg,Prod.snd_neg] <;> omega
  rw [he,tube_east,tube_north]
  intro hn
  apply h.untied (t-1) x
  unfold H increment
  rw [hn]

#print axioms tube_ray_eq
#print axioms tube_contacts_singleton
#print axioms tubeGood_ae
#print axioms TubeGood.untied_site
end KpzJumpAudit.FiniteLPP
