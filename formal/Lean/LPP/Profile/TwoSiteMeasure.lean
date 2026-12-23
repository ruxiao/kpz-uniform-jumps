module

public import LPP.Profile.MarkedEvent
public import LPP.Profile.Kernel
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Sum

/-!
# The measure in (4.6) on the full experiment, p. 52

Keep the age, station, noises and the stationary state. This supports
restrictions on the age and tests of all the data. Each summand is finite.
The total mass still needs the remote-age bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Profile
open Stationary

abbrev Trial := (ℝ × ℝ) × State
abbrev Record := ℕ × ℤ × Trial

def unitNoise : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance : IsProbabilityMeasure unitNoise where
  measure_univ := by
    rw [unitNoise, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num

def noiseSquare := unitNoise.prod unitNoise

instance : IsProbabilityMeasure noiseSquare := by unfold noiseSquare; infer_instance

def trialLaw (ν : ProbabilityMeasure State) : Measure Trial :=
  noiseSquare.prod (ν : Measure State)

instance (ν : ProbabilityMeasure State) : IsProbabilityMeasure (trialLaw ν) := by
  unfold trialLaw
  infer_instance

def pairEvent (s : ℕ) (x i j : ℤ) : Set Trial :=
  {t | MarkedPair s x i j 0 t.1.1 t.1.2 t.2}

theorem measurableSet_pairEvent (s : ℕ) (x i j : ℤ) : MeasurableSet (pairEvent s x i j) :=
  measurableSet_markedPair s x i j measurable_snd measurable_const
    measurable_fst.fst measurable_fst.snd

def result (r : Record) : Row :=
  markedOutput r.1 r.2.1 0 r.2.2.1.1 r.2.2.1.2 r.2.2.2

theorem measurable_result : Measurable result := by
  apply measurable_from_prod_countable_right
  intro s
  apply measurable_from_prod_countable_right
  intro x
  exact measurable_markedOutput s x measurable_snd measurable_const
    measurable_fst.fst measurable_fst.snd

def tag (s : ℕ) (x : ℤ) (t : Trial) : Record := (s,x,t)

theorem measurable_tag (s : ℕ) (x : ℤ) : Measurable (tag s x) :=
  measurable_const.prodMk (measurable_const.prodMk measurable_id)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : ProbabilityMeasure State) (i j : ℤ)

/-- The part of (4.6) at fixed age and marked station. -/
def piece (s : ℕ) (x : ℤ) : Measure Trial :=
  ((trialLaw ν).restrict (pairEvent s x i j)).withDensity
    (fun t => ENNReal.ofReal (KF μ t.1.1 t.1.2))

theorem piece_le (s : ℕ) (x : ℤ) : piece μ ν i j s x ≤ trialLaw ν := by
  have h : (fun t : Trial => ENNReal.ofReal (KF μ t.1.1 t.1.2)) ≤ᵐ[
      (trialLaw ν).restrict (pairEvent s x i j)] (1 : Trial → ℝ≥0∞) :=
    ae_of_all _ fun _ => ENNReal.ofReal_le_one.mpr (KF_le_one ..)
  refine (withDensity_mono h).trans ?_
  rw [withDensity_one]
  exact Measure.restrict_le_self

instance (s : ℕ) (x : ℤ) : IsFiniteMeasure (piece μ ν i j s x) :=
  isFiniteMeasure_of_le _ (piece_le μ ν i j s x)

theorem piece_eq_zero (s : ℕ) (x : ℤ)
    (h : x ∉ Icc (i-s) i ∨ x+1 ∉ Icc (j-s) j ∨ j ≤ i) :
    piece μ ν i j s x = 0 := by
  have he : pairEvent s x i j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    change MarkedPair s x i j 0 t.1.1 t.1.2 t.2 at ht
    exact h.elim (fun hx => hx ht.range.1) (fun h' =>
      h'.elim (fun hx => hx ht.range.2) ht.dist.1.not_ge)
  simp [piece, he]

/-- At fixed age only the backward cone of i contributes. -/
def ageLaw (s : ℕ) : Measure Record :=
  ∑ x ∈ Finset.Icc (i-s) i, (piece μ ν i j s x).map (tag s x)

instance (s : ℕ) : IsFiniteMeasure (ageLaw μ ν i j s) := by
  unfold ageLaw
  infer_instance

/-- The two-site measure on all data in the experiment. -/
def twoSiteLaw : Measure Record := Measure.sum (ageLaw μ ν i j)

/-- Action of (4.6) on a nonnegative test of the output row. -/
def Dij (T : Row → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r, T (result r) ∂twoSiteLaw μ ν i j

theorem Dij_one : Dij μ ν i j (fun _ => 1) = twoSiteLaw μ ν i j univ := lintegral_one

end LPP.Profile
