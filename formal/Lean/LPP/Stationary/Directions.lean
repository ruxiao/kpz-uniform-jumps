module

public import LPP.Stationary.Limit
public import LPP.Vendor.FPP.Birkhoff

/-!
# Directional averages without ergodicity (p. 35)

Stationarity and integrability suffice. The origin and every lattice translate share
the same random directional limit. No deterministic value is assumed for that limit.
-/

@[expose] public section
open MeasureTheory Filter Topology

namespace LPP.Stationary
noncomputable section

variable {π : ProbabilityMeasure Environment} {ν : ProbabilityMeasure State}

def fromZero (u : Site) (s : State) := increment s 0 u

theorem RecoveringLaw.preserving (h : RecoveringLaw π ν) (u : Site) :
    MeasurePreserving (shift u) (ν : Measure State) (ν : Measure State) :=
  ⟨(continuous_shift u).measurable, congrArg ProbabilityMeasure.toMeasure (h.stationary u)⟩

theorem iterate_increment (u : Site) (n : ℕ) (s : State) (x y : Site) :
    increment ((shift u)^[n] s) x y = increment s (x + n • u) (y + n • u) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift_increment, ih, succ_nsmul, add_comm (n • u)]
    simp only [add_assoc]

theorem birkhoffSum_increment (s : State) (u : Site) (n : ℕ) :
    birkhoffSum (shift u) (fromZero u) n s = fromZero (n • u) s := by
  induction n with
  | zero => simp [birkhoffSum, fromZero, increment]
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ih]
    unfold fromZero
    rw [iterate_increment, zero_add, increment_add, succ_nsmul, add_comm u]

theorem birkhoffAverage_increment (s : State) (u : Site) (n : ℕ) :
    birkhoffAverage ℝ (shift u) (fromZero u) n s = increment s 0 (n • u) / n := by
  rw [birkhoffAverage, birkhoffSum_increment, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  rfl

def slope (ν : ProbabilityMeasure State) (u : Site) :=
  (ν : Measure State)[fromZero u | MeasurableSpace.invariants (shift u)]

theorem RecoveringLaw.direction_l1 (h : RecoveringLaw π ν) (u : Site)
    (hint : Integrable (fromZero u) (ν : Measure State)) :
    Tendsto (fun n : ℕ => eLpNorm (fun s => increment s 0 (n • u) / n - slope ν u s)
      1 (ν : Measure State)) atTop (𝓝 0) := by
  simpa only [birkhoffAverage_increment, slope] using
    AhlbergHoffman.tendsto_eLpNorm_birkhoffAverage_sub_condExp (h.preserving u) hint

/-- The change of base point equals the difference of two Birkhoff averages
of the transverse increment. These converge to the same conditional mean. -/
theorem translated_average (s : State) (u z : Site) (n : ℕ) :
    increment s z (n • u + z) / n =
      birkhoffAverage ℝ (shift u) (fromZero u) n s +
      (birkhoffAverage ℝ (shift u) (fromZero z) n (shift u s) -
       birkhoffAverage ℝ (shift u) (fromZero z) n s) := by
  rw [birkhoffAverage_apply_sub_birkhoffAverage, birkhoffAverage_increment]
  unfold fromZero
  rw [iterate_increment, zero_add, add_comm z (n • u), smul_eq_mul]
  simp only [increment, div_eq_mul_inv]
  ring

theorem RecoveringLaw.direction_from (h : RecoveringLaw π ν)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) (u z : Site) :
    ∀ᵐ s ∂(ν : Measure State), Tendsto (fun n : ℕ => increment s z (n • u + z) / n)
      atTop (𝓝 (slope ν u s)) := by
  have hT := h.preserving u
  have hf := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT (hint u)
  have hg := AhlbergHoffman.ae_tendsto_birkhoffAverage_condExp hT (hint z)
  have hi := AhlbergHoffman.condExp_invariants_comp (μ := (ν : Measure State))
    (T := shift u) (fromZero z)
  filter_upwards [hf, hg, hT.quasiMeasurePreserving.ae hg] with s hs hz hzs
  have he := congrFun hi s
  simp only [Function.comp_apply] at he
  rw [he] at hzs
  simpa only [translated_average, slope, sub_self, add_zero] using hs.add (hzs.sub hz)

/-- One almost-sure statement, simultaneous in both the start and lattice direction. -/
theorem RecoveringLaw.directions (h : RecoveringLaw π ν)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) :
    ∀ᵐ s ∂(ν : Measure State), ∀ u z : Site, Tendsto (fun n : ℕ =>
      increment s z (n • u + z) / n) atTop (𝓝 (slope ν u s)) :=
  ae_all_iff.mpr fun u => ae_all_iff.mpr fun z => h.direction_from hint u z

theorem RecoveringLaw.slope_invariant (h : RecoveringLaw π ν)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) (u z : Site) :
    (fun s => slope ν u (shift z s)) =ᵐ[(ν : Measure State)] slope ν u := by
  filter_upwards [h.direction_from hint u z, (h.preserving z).quasiMeasurePreserving.ae
    (h.direction_from hint u 0)] with s hs hs'
  simp only [add_zero, shift_increment, zero_add] at hs'
  exact tendsto_nhds_unique hs' hs

end
end LPP.Stationary
