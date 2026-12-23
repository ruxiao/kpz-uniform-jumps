module

public import LPP.Directional.BracketCross
import Mathlib.Tactic.Linarith

/-!
# The deterministic bracket in the proof of Proposition 4.1, pp. 51–52

All three states are compared at a common realization of the weights.
The middle label needs no prescribed recovering path. Its two rays, one
from each starting point, test the same bounds as the passage differences.
Arbitrarily short brackets then give the limit for every pair of sites.
The probabilistic shrinking of the brackets is separate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Directional
open Stationary Shape Landscape

/-- A common bracket for one field increment and all sufficiently far
passage differences near the contact interval. -/
def EdgeBracket (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (s : State) (x y : Site) (a b : ℝ) : Prop :=
  increment s x y ∈ Icc a b ∧ ∀ᶠ z in contactFilter μ p,
    passageTo (weights s) x z - passageTo (weights s) y z ∈ Icc a b

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {lo p hi : ℝ}
  {sl s sh : State} {x y : Site} {a b : ℝ}

theorem DirectedState.edgeBracket (hs : DirectedState μ p s) (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p)
    (h : ∀ᶠ z in contactFilter μ p,
      passageTo (weights s) x z - passageTo (weights s) y z ∈ Icc a b) :
    EdgeBracket μ p s x y a b := by
  obtain ⟨i,hi,hy⟩ := ((hs.ray_tendsto hμ hp x).eventually
    (h.and (eventually_reachable hμ hp y))).exists
  obtain ⟨j,hj,hx⟩ := ((hs.ray_tendsto hμ hp y).eventually
    (h.and (eventually_reachable hμ hp x))).exists
  exact ⟨⟨hj.1.trans (ray_upper hs.1 y j hx), (ray_lower hs.1 x i hy).trans hi.2⟩,h⟩

theorem northwest_bracket (hμ : ConditionB μ) (hlo : (∫ t, t ∂μ) < lo)
    (hlp : lo < p) (hph : p < hi)
    (hlt₁ : ∀ a ∈ contacts μ lo, ∀ b ∈ contacts μ p, b < a)
    (hlt₂ : ∀ a ∈ contacts μ p, ∀ b ∈ contacts μ hi, b < a)
    (hsl : DirectedState μ lo sl) (hs : DirectedState μ p s) (hsh : DirectedState μ hi sh)
    (hwl : weights sl = weights s) (hwh : weights sh = weights s) (hxy : Northwest x y) :
    EdgeBracket μ p s x y (increment sl x y) (increment sh x y) := by
  have hp := hlo.trans hlp
  apply hs.edgeBracket hμ hp
  filter_upwards [eventually_right_ray hμ hlo hlp hlt₁ hsl x,
    eventually_left_ray hμ hp hph hlt₂ hsh y,
    eventually_reachable hμ hp x, eventually_reachable hμ hp y] with z hr hl hx hy
  exact ⟨hwl ▸ right_ray_lower hsl.1 hxy hy hr, hwh ▸ left_ray_upper hsh.1 hxy hx hl⟩

theorem bracket (hμ : ConditionB μ) (hlo : (∫ t, t ∂μ) < lo)
    (hlp : lo < p) (hph : p < hi)
    (hlt₁ : ∀ a ∈ contacts μ lo, ∀ b ∈ contacts μ p, b < a)
    (hlt₂ : ∀ a ∈ contacts μ p, ∀ b ∈ contacts μ hi, b < a)
    (hsl : DirectedState μ lo sl) (hs : DirectedState μ p s) (hsh : DirectedState μ hi sh)
    (hwl : weights sl = weights s) (hwh : weights sh = weights s) (x : Site) :
    EdgeBracket μ p s x (east x) (increment sl x (east x)) (increment sh x (east x)) ∧
    EdgeBracket μ p s x (north x) (increment sh x (north x)) (increment sl x (north x)) := by
  have he := northwest_bracket hμ hlo hlp hph hlt₁ hlt₂ hsl hs hsh hwl hwh
    (show Northwest x (east x) by simp [Northwest,east])
  have hn := northwest_bracket hμ hlo hlp hph hlt₁ hlt₂ hsl hs hsh hwl hwh
    (show Northwest (north x) x by simp [Northwest,north])
  refine ⟨he, ?_, ?_⟩
  · obtain ⟨h₁,h₂⟩ := hn.1
    unfold increment at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂]
  · filter_upwards [hn.2] with z hz
    obtain ⟨h₁,h₂⟩ := hz
    unfold increment at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂]

/-- Each edge can use its own brackets, without coupling the choices
as the tolerance varies or across different edges. -/
def SmallBrackets (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (s : State) (x y : Site) :
    Prop := ∀ ε : ℝ, 0 < ε → ∃ a b, b - a < ε ∧ EdgeBracket μ p s x y a b

theorem SmallBrackets.tendsto (h : SmallBrackets μ p s x y) :
    Tendsto (fun z => passageTo (weights s) x z - passageTo (weights s) y z)
      (contactFilter μ p) (𝓝 (increment s x y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,b,hab,⟨ha,hb⟩,ht⟩ := h ε hε
  filter_upwards [ht] with z hz
  obtain ⟨hw,hv⟩ := hz
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hw,hb,hab], by linarith only [hv,ha,hab]⟩

private theorem along_path (he : ∀ x, SmallBrackets μ p s x (east x))
    (hn : ∀ x, SmallBrackets μ p s x (north x)) (r : Path x y) :
    Tendsto (fun z => passageTo (weights s) x z - passageTo (weights s) y z)
      (contactFilter μ p) (𝓝 (increment s x y)) := by
  induction r with
  | nil => simp only [increment, sub_self]; exact tendsto_const_nhds
  | @cons x u y e _ ih =>
    have h : SmallBrackets μ p s x u := by
      rcases e with rfl | rfl
      · exact he x
      · exact hn x
    simpa only [increment_add, sub_add_sub_cancel] using h.tendsto.add ih

/-- The contact-interval limit for every pair, including pairs not joined
by a directed path. The common upper site allows both paths to telescope. -/
theorem tendsto_of_brackets (he : ∀ x, SmallBrackets μ p s x (east x))
    (hn : ∀ x, SmallBrackets μ p s x (north x)) (x y : Site) :
    Tendsto (fun z => passageTo (weights s) x z - passageTo (weights s) y z)
      (contactFilter μ p) (𝓝 (increment s x y)) := by
  obtain ⟨r⟩ := Path.nonempty_iff.mpr (le_sup_left : x ≤ x ⊔ y)
  obtain ⟨t⟩ := Path.nonempty_iff.mpr (le_sup_right : y ≤ x ⊔ y)
  simpa only [increment, sub_sub_sub_cancel_right, Pi.div_apply, Pi.sub_apply] using
    (along_path he hn r).sub (along_path he hn t)

/-- In particular (1.1) holds simultaneously for all targets approaching
any fixed direction in the interval. -/
theorem inDirection_of_brackets (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (he : ∀ x, SmallBrackets μ p s x (east x))
    (hn : ∀ x, SmallBrackets μ p s x (north x))
    {v : ℝ} (hv : v ∈ simplexContacts μ (Shape.slope μ p))
    (x y : Site) {z : ℕ → Site} (hz : InDirection v z) :
    Tendsto (fun n => passageTo (weights s) x (z n) - passageTo (weights s) y (z n))
      atTop (𝓝 (increment s x y)) :=
  (tendsto_of_brackets he hn x y).comp (tendsto_contact_of_direction hμ hp hv hz)

end LPP.Directional
