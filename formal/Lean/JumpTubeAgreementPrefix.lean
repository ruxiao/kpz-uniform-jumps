import JumpTubeAgreementFinite

set_option maxHeartbeats 1400000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Strict preference at a site persists for the finite targets once
the layer is large enough. -/
theorem TubeGood.strict_choice {d : ℝ} {B : BusemannField} {ω : Environment}
    (h : TubeGood d B ω) (a : LPP.Site) :
    ∀ᶠ n in atTop, ∀ b, Step a b → b ≠ nextSite (actualTiltState B ω) a →
      passageTo ω b (layerTarget (uniformContact d) n) <
        passageTo ω (nextSite (actualTiltState B ω) a) (layerTarget (uniformContact d) n) := by
  let s := actualTiltState B ω
  have he : B ω (east a) (north a) = height s (east a) - height s (north a) :=
    eq_sub_of_add_eq (h.cocycle (east a) (north a) 0)
  have hh := h.limit (east a) (north a)
  rcases lt_or_gt_of_ne (h.untied_site a) with hw|hw
  · have hneg : B ω (east a) (north a) < 0 := he.trans_lt (sub_neg.mpr hw)
    have hnext : nextSite s a = north a := by
      unfold nextSite increment
      exact ite_eq_right (not_le.mpr (sub_lt_sub_left hw _))
    filter_upwards [hh.eventually (gt_mem_nhds hneg)] with n hn b hb hne
    rw [hnext] at hne ⊢
    rcases hb with rfl|rfl
    · exact sub_neg.mp hn
    · exact (hne rfl).elim
  · have hpos : 0 < B ω (east a) (north a) := (sub_pos.mpr hw).trans_eq he.symm
    have hnext : nextSite s a = east a := by
      unfold nextSite increment
      exact ite_eq_left (sub_le_sub_left hw.le _)
    filter_upwards [hh.eventually (lt_mem_nhds hpos)] with n hn b hb hne
    rw [hnext] at hne ⊢
    rcases hb with rfl|rfl
    · exact (hne rfl).elim
    · exact sub_pos.mp hn

theorem geodesic_preferred_step {ω : Environment} {a b c z : LPP.Site}
    (e : Step a b) (p : LPP.Path b z) (hp : (LPP.Path.cons e p).IsGeodesic ω)
    (ec : Step a c) (hc : c ≤ z) :
    passageTo ω c z ≤ passageTo ω b z := by
  obtain ⟨q,hq⟩ := exists_geodesic ω hc
  have h := (LPP.Path.cons ec q).departure_le ω
  have hh := p.departure_le ω
  unfold LPP.Path.IsGeodesic at hp
  rw [LPP.Path.departure_cons, hq, ←hp, LPP.Path.departure_cons] at h
  rw [passageTo,passageTo,dite_eq_left hc,dite_eq_left p.le]
  exact (le_of_add_le_add_left h).trans hh

theorem tube_stable_step {ω : Environment} {a z : LPP.Site} {s : State} {k : ℕ}
    (ha : nextSite s a ≤ z)
    (hc : ∀ b, Step a b → b ≠ nextSite s a → passageTo ω b z < passageTo ω (nextSite s a) z)
    (hs : ∀ p : LPP.Path (nextSite s a) z, p.IsGeodesic ω →
      pathVertex p k = ray s (nextSite s a) k)
    (p : LPP.Path a z) (hp : p.IsGeodesic ω) :
    pathVertex p (k+1) = ray s a (k+1) := by
  cases p with
  | nil =>
    have hstep := (next_step s a).layer_eq
    have hle := layer_mono ha
    omega
  | @cons _ b z e p =>
    have he : b = nextSite s a := by
      by_contra hn
      exact (hc b e hn).not_ge (geodesic_preferred_step e p hp (next_step s a) ha)
    subst b
    have hg : p.IsGeodesic ω := geodesic_suffix ω
      (LPP.Path.cons e (LPP.Path.nil _)) p hp
    rw [show ray s a (k+1) = ray s (nextSite s a) k from Function.iterate_succ_apply _ _ _]
    exact hs p hg

/-- For every fixed depth, the corresponding vertex of every finite
maximizer stabilizes to the actual recovering ray, almost surely. -/
theorem TubeGood.prefix_stable {d : ℝ} {B : BusemannField} {ω : Environment}
    (h : TubeGood d B ω) (a : LPP.Site) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ p : LPP.Path a (layerTarget (uniformContact d) n),
      p.IsGeodesic ω → pathVertex p k = ray (actualTiltState B ω) a k := by
  induction k generalizing a with
  | zero => exact Eventually.of_forall fun _ _ _ => rfl
  | succ k ih =>
    have hv := uniform_contact_interior d
    let b := nextSite (actualTiltState B ω) a
    filter_upwards [(layerTarget_direction _ hv).eventually_le hv b,
      h.strict_choice a,ih b] with n hn hc hs
    exact tube_stable_step hn hc hs

#print axioms TubeGood.strict_choice
#print axioms geodesic_preferred_step
#print axioms TubeGood.prefix_stable
end KpzJumpAudit.FiniteLPP
