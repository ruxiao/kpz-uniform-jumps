module

public import LPP.Paths.Basic
public import LPP.Vendor.FPP.WeakLimit

/-!
# Stationary limits, p. 35

The axes are already reversed. A state records H(-x) and the vertex weight at x.
The update need only hold with probability tending to one at each fixed site.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LPP.Stationary
noncomputable section

abbrev State := Site → ℝ × ℝ
abbrev Environment := Site → ℝ
def height (s : State) (x : Site) : ℝ := (s x).1
def weights (s : State) : Environment := fun x => (s x).2
def increment (s : State) (x y : Site) := height s x - height s y

/-- Translate both fields and recenter the height at the new origin. -/
def shift (z : Site) (s : State) : State :=
  fun x => (increment s (x + z) z, weights s (x + z))

theorem increment_add (s : State) (x y z : Site) :
    increment s x y + increment s y z = increment s x z := by
  simp only [increment, sub_add_sub_cancel]

theorem shift_increment (z : Site) (s : State) (x y : Site) :
    increment (shift z s) x y = increment s (x + z) (y + z) := by
  simp [increment, shift, height]

theorem shift_shift (z w : Site) (s : State) :
    shift z (shift w s) = shift (z + w) s := by
  funext x
  apply Prod.ext
  · change increment (shift w s) (x + z) z = increment s (x + (z + w)) (z + w)
    rw [shift_increment, add_assoc]
  · simp [shift, weights, add_assoc]

theorem continuous_shift (z : Site) : Continuous (shift z) := by
  unfold shift weights increment height
  fun_prop

theorem continuous_weights : Continuous weights := by
  unfold weights
  fun_prop

def Update (x : Site) (s : State) : Prop :=
  height s x - max (height s (east x)) (height s (north x)) = weights s x

theorem closed_update (x : Site) : IsClosed {s | Update x s} := by
  unfold Update height weights
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem recovery {s : State} {x : Site} (h : Update x s) :
    min (increment s x (east x)) (increment s x (north x)) = weights s x := by
  unfold increment
  rcases le_total (height s (east x)) (height s (north x)) with hle | hle
  · rw [min_eq_right (sub_le_sub_left hle _)]
    simpa only [Update, max_eq_right hle] using h
  · rw [min_eq_left (sub_le_sub_left hle _)]
    simpa only [Update, max_eq_left hle] using h

/-- Apply Portmanteau at each site before taking a countable intersection. -/
theorem updates_in_limit {μ : ℕ → ProbabilityMeasure State} {ν : ProbabilityMeasure State}
    (h : Tendsto μ atTop (𝓝 ν))
    (herr : ∀ x, Tendsto (fun n => (μ n : Measure State) {s | ¬Update x s})
      atTop (𝓝 0)) :
    ∀ᵐ s ∂(ν : Measure State), ∀ x, Update x s := by
  rw [ae_all_iff]
  intro x
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (closed_update x).isOpen_compl
  change (ν : Measure State) {s | ¬ Update x s} ≤
    liminf (fun n => (μ n : Measure State) {s | ¬ Update x s}) atTop at hu
  rw [(herr x).liminf_eq] at hu
  exact le_antisymm hu bot_le

/-- A law of increments jointly stationary with the prescribed weight field. -/
structure RecoveringLaw (π : ProbabilityMeasure Environment) (ν : ProbabilityMeasure State) : Prop where
  marginal : ν.map weights = π
  stationary : ∀ z, ν.map (shift z) = ν
  localRule : ∀ᵐ s ∂(ν : Measure State), ∀ x, Update x s

/-- Compactness and identification on p. 35 conditional on coordinate tightness,
the weight marginal and the two finite-volume errors. No ergodicity is assumed. -/
theorem exists_recovering_limit (μ : ℕ → ProbabilityMeasure State)
    (π : ProbabilityMeasure Environment)
    (htight : ∀ x : Site, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (ℝ × ℝ),
      IsCompact K ∧ ∀ n, (μ n : Measure State) {s | s x ∉ K} ≤ ε)
    (hmarg : ∀ n, (μ n).map weights = π)
    (hshift : ∀ z, ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
      ∀ n, ∀ A, MeasurableSet A →
        (μ n : Measure State) (shift z ⁻¹' A) ≤ (μ n : Measure State) A + ε n)
    (hrow : ∀ x, Tendsto (fun n => (μ n : Measure State) {s | ¬Update x s})
      atTop (𝓝 0)) :
    ∃ (ν : ProbabilityMeasure State) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun n => μ (φ n)) atTop (𝓝 ν) ∧ RecoveringLaw π ν := by
  obtain ⟨ν, φ, hφ, hlim⟩ :=
    AhlbergHoffman.WeakLimit.exists_subseq_tendsto_pi (E := fun _ : Site => ℝ × ℝ) μ htight
  refine ⟨ν, φ, hφ, hlim, ?_, ?_, ?_⟩
  · exact AhlbergHoffman.WeakLimit.map_eq_of_tendsto hlim continuous_weights
      (fun n => hmarg (φ n))
  · intro z
    obtain ⟨ε, hε, he⟩ := hshift z
    exact AhlbergHoffman.WeakLimit.map_eq_self_of_tendsto hlim (continuous_shift z)
      (hε.comp hφ.tendsto_atTop) (fun n => he (φ n))
  · exact updates_in_limit hlim (fun x => (hrow x).comp hφ.tendsto_atTop)

end
end LPP.Stationary
