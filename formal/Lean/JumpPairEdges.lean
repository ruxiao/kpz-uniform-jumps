import JumpUniformJumpGrid
import JumpRightLimitStep

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- The antidiagonal increment starting at north x is east minus
north. Recovery fixes the smaller of those two edge increments. -/
def edgeFromJ (ω : Environment) (J : LPP.Site → ℝ) (x y : LPP.Site) : ℝ :=
  ω x + max 0 (if y = east x then J (north x) else -J (north x))

def pathFromJ (ω : Environment) (J : LPP.Site → ℝ) :
    {x y : LPP.Site} → LPP.Path x y → ℝ
  | _, _, .nil _ => 0
  | _, _, @LPP.Path.cons x z _ _ p => edgeFromJ ω J x z + pathFromJ ω J p

/-- Use two finite paths to a common upper bound. No comparability
of the given endpoints is required. -/
def pairFromJ (ω : Environment) (J : LPP.Site → ℝ) (x y : LPP.Site) : ℝ :=
  pathFromJ ω J (Classical.choice (LPP.Path.nonempty_iff.mpr (le_sup_left : x ≤ x ⊔ y))) -
  pathFromJ ω J (Classical.choice (LPP.Path.nonempty_iff.mpr (le_sup_right : y ≤ x ⊔ y)))

theorem edgeFromJ_eq {ω : Environment} {B : LPP.Site → LPP.Site → ℝ}
    (hc : ∀ x y z, B x y + B y z = B x z)
    (hr : ∀ x, min (B x (east x)) (B x (north x)) = ω x)
    {x y : LPP.Site} (hs : LPP.Step x y) :
    edgeFromJ ω (fun z => B z (z+(1,-1))) x y = B x y := by
  have he : north x + (1,-1) = east x := by ext <;> simp [north,east]
  have hn : north x ≠ east x := by simp [north,east]
  have h := hc x (north x) (east x)
  have hmin := hr x
  rcases hs with rfl | rfl
  · simp only [edgeFromJ, ite_true, he]
    rcases le_total (B x (east x)) (B x (north x)) with hle|hle
    · rw [min_eq_left hle] at hmin
      rw [max_eq_left (by linarith only [h,hle])]
      linarith
    · rw [min_eq_right hle] at hmin
      rw [max_eq_right (by linarith only [h,hle])]
      linarith
  · simp only [edgeFromJ, ite_eq_right hn, he]
    rcases le_total (B x (east x)) (B x (north x)) with hle|hle
    · rw [min_eq_left hle] at hmin
      rw [max_eq_right (by linarith only [h,hle])]
      linarith
    · rw [min_eq_right hle] at hmin
      rw [max_eq_left (by linarith only [h,hle])]
      linarith

theorem pathFromJ_eq {ω : Environment} {B : LPP.Site → LPP.Site → ℝ}
    (hc : ∀ x y z, B x y + B y z = B x z)
    (hr : ∀ x, min (B x (east x)) (B x (north x)) = ω x)
    {x y : LPP.Site} (p : LPP.Path x y) :
    pathFromJ ω (fun z => B z (z+(1,-1))) p = B x y := by
  induction p with
  | nil x =>
    rw [pathFromJ]
    linarith only [hc x x x]
  | cons e _ ih => rw [pathFromJ, edgeFromJ_eq hc hr e, ih, hc]

theorem pairFromJ_eq {ω : Environment} {B : LPP.Site → LPP.Site → ℝ}
    (hc : ∀ x y z, B x y + B y z = B x z)
    (hr : ∀ x, min (B x (east x)) (B x (north x)) = ω x)
    (x y : LPP.Site) : pairFromJ ω (fun z => B z (z+(1,-1))) x y = B x y := by
  unfold pairFromJ
  rw [pathFromJ_eq hc hr, pathFromJ_eq hc hr]
  exact sub_eq_of_eq_add (hc x y (x ⊔ y)).symm

theorem pathFromJ_continuous {x y : LPP.Site} (p : LPP.Path x y) :
    Continuous fun q : Environment × (LPP.Site → ℝ) => pathFromJ q.1 q.2 p := by
  induction p with
  | nil => exact continuous_const
  | @cons x z y e p ih =>
    simp only [pathFromJ]
    refine Continuous.add ?_ ih
    change Continuous fun q : Environment × (LPP.Site → ℝ) => edgeFromJ q.1 q.2 x z
    by_cases h : z = east x <;> simp only [edgeFromJ,h,ite_true,ite_false] <;> fun_prop

theorem pairFromJ_continuous (x y : LPP.Site) :
    Continuous fun q : Environment × (LPP.Site → ℝ) => pairFromJ q.1 q.2 x y :=
  (pathFromJ_continuous _).sub (pathFromJ_continuous _)

theorem pathFromJ_step (ω : Environment) (J : LPP.Site → ℝ → ℝ)
    (hs : ∀ x, LocalJumpStep (J x)) {x y : LPP.Site} (p : LPP.Path x y) :
    LocalJumpStep fun d => pathFromJ ω (fun z => J z d) p := by
  induction p with
  | nil => exact LocalJumpStep.const 0
  | @cons x z y _ p ih =>
    exact ((LocalJumpStep.const (ω x)).map₂ (hs (north x))
      (fun w j => w + max 0 (if z = east x then j else -j))).add ih

theorem pairFromJ_step (ω : Environment) (J : LPP.Site → ℝ → ℝ)
    (hs : ∀ x, LocalJumpStep (J x)) (x y : LPP.Site) :
    LocalJumpStep fun d => pairFromJ ω (fun z => J z d) x y :=
  (pathFromJ_step ω J hs _).sub (pathFromJ_step ω J hs _)

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

theorem recovery_ae (d : ℝ) : ∀ᵐ ω ∂iid uniformWeights, ∀ x,
    min (F.B d ω x (east x)) (F.B d ω x (north x)) = ω x := by
  obtain ⟨_,_,H⟩ := uniform_stationary_profile_compact d d le_rfl
  obtain ⟨ν,B,hν,_,hr,hb,_⟩ := H d ⟨le_rfl, le_rfl⟩
  have hu := (actualTiltState_preserving hν hr).quasiMeasurePreserving.ae hν.localRule
  filter_upwards [hu,(F.limit d).unique hb (uniform_contact_interior d),
    actual_busemann_cocycle (uniform_contact_interior d) hb] with ω hw he hc x
  have h := LPP.Stationary.recovery (hw x)
  change min (B ω x 0 - B ω (east x) 0) (B ω x 0 - B ω (north x) 0) = ω x at h
  rw [he, ←sub_eq_of_eq_add (hc x (east x) 0).symm, ←sub_eq_of_eq_add (hc x (north x) 0).symm]
  exact h

theorem pairFromJ_ae (d : ℝ) : ∀ᵐ ω ∂iid uniformWeights, ∀ x y,
    pairFromJ ω (fun z => F.J z d ω) x y = F.B d ω x y := by
  filter_upwards [actual_busemann_cocycle (uniform_contact_interior d) (F.limit d),
    F.recovery_ae d] with ω hc hr x y
  exact pairFromJ_eq hc hr x y

#print axioms pairFromJ_eq
#print axioms pairFromJ_continuous
#print axioms pairFromJ_step
#print axioms recovery_ae
#print axioms pairFromJ_ae
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
