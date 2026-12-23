module

public import LPP.Disjoint.Paths
public import LPP.Paths.Crossing
import LPP.LowerTail.MarkTerminalVisit
import LPP.LowerTail.Resample
import Mathlib.Tactic.Linarith

/-!
# Strict inequalities on arbitrary row paths, p. 43

The endpoint and threshold may depend on the path index. The certificate
uses the actual visited vertices, including both endpoints. For atomless
weights there are almost surely no ties with prescribed thresholds in
any countable family of nonempty path sums.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Disjoint

/-- A fixed row path with deterministic centering and score threshold. -/
structure RowTest where
  start : Site
  finish : Site
  path : Path start finish
  p : ℝ
  q : ℝ
  threshold : ℝ

namespace RowTest

def test (a : RowTest) : PathTest := PathTest.rowGT a.path a.p a.q a.threshold

def wins (a : RowTest) (ω : Site → ℝ) : Prop := a.threshold < a.path.rowScore ω a.p a.q

def separate (a b : RowTest) : Prop := ∀ v : Site, a.path.Visits v → ¬ b.path.Visits v

theorem visits_iff (a : RowTest) (v : Site) : a.path.Visits v ↔ v ∈ a.test.sites :=
  a.path.visits_iff_mem_insert

theorem separate_iff (a b : RowTest) : a.separate b ↔ Disjoint a.test.sites b.test.sites := by
  rw [Finset.disjoint_left]
  exact ⟨fun h v hv hy => h v ((a.visits_iff v).mpr hv) ((b.visits_iff v).mpr hy),
    fun h v hv hy => h ((a.visits_iff v).mp hv) ((b.visits_iff v).mp hy)⟩

end RowTest

namespace PathFamily

variable {ι κ : Type*} [Countable ι] [Countable κ]

def rows (a : ι → RowTest) : PathFamily := ofIndexed (fun i => (a i).test)

theorem mem_rows (a : ι → RowTest) (ω : Site → ℝ) :
    ω ∈ (rows a).event ↔ ∃ i, (a i).wins ω :=
  mem_event_ofIndexed _ _

theorem mem_pair_rows (a : ι → RowTest) (b : κ → RowTest) (ω : Site → ℝ) :
    ω ∈ ((rows a).pair (rows b)).event ↔
      ∃ i j, (a i).separate (b j) ∧ (a i).wins ω ∧ (b j).wins ω := by
  rw [mem_pair_event]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hd, hi, hj⟩
    exact ⟨i, j, ((a i).separate_iff (b j)).mpr hd, hi, hj⟩
  · rintro ⟨i, j, hd, hi, hj⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, ((a i).separate_iff (b j)).mp hd, hi, hj⟩

end PathFamily

open LowerTail

/-- Resample any one vertex of a nonempty set. For fixed outside weights
at most one value of that vertex can attain a given sum. -/
theorem ae_sum_ne (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {S : Finset Site} (hs : S.Nonempty) (b : ℝ) :
    ∀ᵐ ω ∂iid μ, ∑ v ∈ S, ω v ≠ b := by
  obtain ⟨v, hv⟩ := hs
  let E := {ω : Site → ℝ | ∑ z ∈ S, ω z = b}
  have he : MeasurableSet E := measurableSet_eq_fun
    (S.measurable_sum fun z _ => measurable_pi_apply z) measurable_const
  have hr := resample_preserving μ v
  rw [ae_iff]
  simp only [not_not]
  change iid μ E = 0
  rw [← hr.measure_preimage he.nullMeasurableSet, Measure.prod_apply (he.preimage hr.measurable)]
  have hzero (ω : Site → ℝ) :
      μ (Prod.mk ω ⁻¹' (resample v ⁻¹' E)) = 0 := by
    refine measure_mono_null (t := {b - ∑ z ∈ S.erase v, ω z}) ?_ (measure_singleton _)
    intro x hx
    change ∑ z ∈ S, resample v (ω, x) z = b at hx
    have hrest : ∑ z ∈ S.erase v, resample v (ω, x) z = ∑ z ∈ S.erase v, ω z :=
      Finset.sum_congr rfl fun z hz => Function.update_of_ne (Finset.mem_erase.mp hz).1 _ _
    rw [← Finset.add_sum_erase S _ hv, hrest, show resample v (ω, x) v = x from
      Function.update_self ..] at hx
    exact eq_sub_of_add_eq hx
  simp only [hzero, lintegral_zero]

theorem ae_sums_ne {κ : Type*} [Countable κ] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (S : κ → Finset Site) (hs : ∀ i, (S i).Nonempty) (b : κ → ℝ) :
    ∀ᵐ ω ∂iid μ, ∀ i, ∑ v ∈ S i, ω v ≠ b i :=
  ae_all_iff.mpr fun i => ae_sum_ne μ (hs i) (b i)

private theorem terminal_notMem_departures {x y : Site} (a : Path x y) :
    y ∉ a.departureSites := by
  induction a with
  | nil => simp [Path.departureSites]
  | cons e a ih =>
    have h := (e.lt.trans_le a.le).ne'
    simp [Path.departureSites, h, ih]

theorem RowTest.ae_ne (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (a : RowTest) :
    ∀ᵐ ω ∂iid μ, a.path.rowScore ω a.p a.q ≠ a.threshold := by
  let b := a.threshold + a.p * ((a.finish.1 : ℝ) - a.start.1) +
    a.q * ((a.finish.2 : ℝ) + 1 - a.start.2)
  have hs : (insert a.finish a.path.departureSites).Nonempty := Finset.insert_nonempty ..
  filter_upwards [ae_sum_ne μ hs b] with ω hω
  intro he
  apply hω
  rw [Finset.sum_insert (terminal_notMem_departures a.path), ← a.path.departure_eq_sum_sites]
  unfold Path.rowScore at he
  unfold b
  linarith only [he]

theorem RowTest.ae_strict_iff {κ : Type*} [Countable κ] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (a : κ → RowTest) :
    ∀ᵐ ω ∂iid μ, ∀ i, (a i).wins ω ↔
      (a i).threshold ≤ (a i).path.rowScore ω (a i).p (a i).q :=
  ae_all_iff.mpr fun i => ((a i).ae_ne μ).mono fun _ h =>
    ⟨fun he => he.le, fun he => lt_of_le_of_ne he h.symm⟩

end LPP.Disjoint
