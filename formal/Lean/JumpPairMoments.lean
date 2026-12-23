import JumpPairCount
import JumpUniformJumpPower

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem pathFromJ_moment {a b q : ℝ} (hq : 0 ≤ q)
    (J : LPP.Site → Environment → ℝ → ℝ) (hJ : ∀ z, CountMoment a b q (J z))
    {x y : LPP.Site} (p : LPP.Path x y) :
    CountMoment a b q (fun ω r => pathFromJ ω (fun z => J z ω r) p) := by
  induction p with
  | nil => exact CountMoment.const a b q _ measurable_const
  | @cons x z y _ p ih =>
    have he : CountMoment a b q (fun ω r => edgeFromJ ω (fun t => J t ω r) x z) := by
      refine (CountMoment.const a b q _ (measurable_pi_apply x)).map₂ (hJ (north x)) hq
        (fun w j => w + max 0 (if z = east x then j else -j)) ?_
      by_cases h : z = east x <;> simp only [h,ite_true,ite_false] <;> fun_prop
    exact he.map₂ ih hq (· + ·) (by fun_prop)

theorem pairFromJ_moment {a b q : ℝ} (hq : 0 ≤ q)
    (J : LPP.Site → Environment → ℝ → ℝ) (hJ : ∀ z, CountMoment a b q (J z))
    (x y : LPP.Site) :
    CountMoment a b q (fun ω r => pairFromJ ω (fun z => J z ω r) x y) :=
  (pathFromJ_moment hq J hJ _).map₂ (pathFromJ_moment hq J hJ _) hq (· - ·) (by fun_prop)

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

theorem JRight_moment_transfer {a b q : ℝ} (x : LPP.Site)
    (h : Integrable (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)^q) (iid uniformWeights)) :
    CountMoment a b q (F.JRight x) :=
  ⟨F.JRight_measurable_at x,F.JRight_step.mono (fun _ hs => hs x),h⟩

theorem slopeRight_moment_of_J {a b q : ℝ} (hq : 0 ≤ q)
    (h : ∀ z, Integrable (fun ω => (jumpCount (F.JRight z ω) a b : ℝ)^q) (iid uniformWeights))
    (x y : LPP.Site) :
    Integrable (fun ω => ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)^q)
      (iid uniformWeights) :=
  (pairFromJ_moment hq F.JRight (fun z => F.JRight_moment_transfer z (h z)) x y).actual

theorem directionRight_moment_of_J {a b : InteriorDirection} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ z, Integrable (fun ω => (jumpCount (F.JRight z ω)
      (-increasingSlope b) (-increasingSlope a) : ℝ)^q) (iid uniformWeights))
    (x y : LPP.Site) :
    Integrable (fun ω => ({v ∈ Icc a b |
      ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)^q) (iid uniformWeights) := by
  have hJ (z : LPP.Site) : CountMoment (increasingSlope a) (increasingSlope b) q (F.JSide true z) :=
    (F.JRight_moment_transfer z (h z)).reflected (F.JRight_mono z) hq
  have hi := (pairFromJ_moment hq (F.JSide true) hJ x y).actual
  refine hi.congr ?_
  refine ae_of_all _ fun ω => ?_
  have hn := direction_ncard (fun r => F.pairVersion true r ω x y) a b
  exact congrArg (fun n : ℕ => (n:ℝ)^q) hn.symm

theorem JRight_jump_moment_nonneg {a b : ℝ} (hab : a ≤ b) (q : ℝ) (hq : 0 ≤ q)
    (hq₂ : q < 2) (z : LPP.Site) :
    Integrable (fun ω => (jumpCount (F.JRight z ω) a b : ℝ)^q) (iid uniformWeights) := by
  by_cases h : 1 ≤ q
  · exact F.JRight_jump_moment hab q h hq₂ z
  have hi := F.JRight_jump_moment hab 1 le_rfl (by norm_num) z
  have hm := (measurable_of_countable (fun i : ℕ => (i:ℝ)^q)).comp
    (F.JRight_count_measurable z a b)
  refine Integrable.mono' ((integrable_const (1:ℝ)).add hi) hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  let X := jumpCount (F.JRight z ω) a b
  change ‖(X:ℝ)^q‖ ≤ (1:ℝ) + (X:ℝ)^(1:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hx : X = 0
  · exact (Real.rpow_le_rpow (by positivity) (by simp [hx] : (X:ℝ) ≤ 1) hq).trans
      (by rw [Real.one_rpow]; exact le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ X by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx) (le_of_not_ge h)).trans
        (le_add_of_nonneg_left zero_le_one)

/-- Counts of the actual discontinuity sets of all pair increments,
including both endpoints of each compact parameter interval. -/
theorem slopeRight_jump_moment {a b : ℝ} (hab : a ≤ b)
    (q : ℝ) (hq : 0 ≤ q) (hq₂ : q < 2) (x y : LPP.Site) :
    Integrable (fun ω => ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)^q)
      (iid uniformWeights) :=
  F.slopeRight_moment_of_J hq (F.JRight_jump_moment_nonneg hab q hq hq₂) x y

theorem directionRight_jump_moment {a b : InteriorDirection} (hab : a ≤ b)
    (q : ℝ) (hq : 0 ≤ q) (hq₂ : q < 2) (x y : LPP.Site) :
    Integrable (fun ω => ({v ∈ Icc a b |
      ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)^q) (iid uniformWeights) :=
  F.directionRight_moment_of_J hq
    (F.JRight_jump_moment_nonneg (neg_le_neg (increasingSlope_strictMono.monotone hab)) q hq hq₂)
    x y

#print axioms pairFromJ_moment
#print axioms JRight_jump_moment_nonneg
#print axioms slopeRight_jump_moment
#print axioms directionRight_jump_moment
#print axioms slopeRight_moment_of_J
#print axioms directionRight_moment_of_J
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
