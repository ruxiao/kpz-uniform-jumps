module

public import LPP.Profile.MomentBasic

/-! # Moments of all lattice increments of the representing field, p. 52 -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace LPP.Profile
open Stationary Directional Shape Landscape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p C r : ℝ} {B : BusemannField}
variable (hmax : MaxBound μ p ν C)

section Increments
include hmax

theorem memLp_centered_line (x u : Site) (hu : u = (1,0) ∨ u = (0,1) ∨ u = (1,-1))
    (i : ℤ) (hr : 1 ≤ r) :
    MemLp (centered p (price μ p) x (x + i • u)) (ENNReal.ofReal r) (ν : Measure State) := by
  have hf := (measurable_centered p (price μ p) x (x + i • u)).aestronglyMeasurable
    (μ := (ν : Measure State))
  refine lt_of_le_of_lt ((eLpNorm_mono_real hf ?_).trans (hmax x u hu r hr i.natAbs))
    ENNReal.ofReal_lt_top
  intro s
  rw [Real.norm_eq_abs]
  exact le_centeredMax _ _ _ _ (Int.natCast_natAbs i).ge s

theorem memLp_centered (x y : Site) (hr : 1 ≤ r) :
    MemLp (centered p (price μ p) x y) (ENNReal.ofReal r) (ν : Measure State) := by
  have h₁ := memLp_centered_line hmax x (1,0) (Or.inl rfl) (y.1 - x.1) hr
  have h₂ := memLp_centered_line hmax (y.1,x.2) (0,1) (Or.inr (Or.inl rfl)) (y.2 - x.2) hr
  rw [show x + (y.1 - x.1) • ((1,0) : Site) = (y.1,x.2) by ext <;> simp] at h₁
  rw [show (y.1,x.2) + (y.2 - x.2) • ((0,1) : Site) = y by ext <;> simp] at h₂
  exact (h₁.add h₂).ae_eq (ae_of_all _ fun s => centered_add p (price μ p) s x (y.1,x.2) y)

theorem memLp_increment (x y : Site) (hr : 1 ≤ r) :
    MemLp (fun s => increment s x y) (ENNReal.ofReal r) (ν : Measure State) := by
  have h := memLp_centered hmax x y hr
  exact (h.add (memLp_const (p * (y - x).1 + price μ p * (y - x).2))).ae_eq
    (ae_of_all _ fun s => sub_add_cancel _ _)

end Increments

variable (hν : RecoveringLaw (iidLaw μ) ν) (hrp : Represents μ p ν B)
include hν hrp

/-- The original weight marginal identifies the law of every increment of
the measurable field with that of its stationary realization. -/
theorem identDistrib_B_increment (x y : Site) :
    ProbabilityTheory.IdentDistrib (fun ω => B ω x y) (fun s => increment s x y)
      (iid μ) (ν : Measure State) := by
  have hw : MeasurePreserving weights (ν : Measure State) (iid μ) := hν.weights_preserving rfl
  have hf : Measurable (fun ω => B ω x y) :=
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hrp.1)
  refine ⟨hf.aemeasurable, (show Measurable (fun s => increment s x y) by
    unfold increment height; fun_prop).aemeasurable, ?_⟩
  rw [← hw.map_eq, Measure.map_map hf hw.measurable]
  exact Measure.map_congr (hrp.2.1.mono fun _ h => h x y)

include hmax

/-- All finite moments at arbitrary sites, including the horizontal variance
coordinates in the definition of the directional rate. -/
theorem memLp_B (x y : Site) (hr : 1 ≤ r) :
    MemLp (fun ω => B ω x y) (ENNReal.ofReal r) (iid μ) :=
  (identDistrib_B_increment hν hrp x y).symm.memLp_snd (memLp_increment hmax x y hr)

theorem memLp_B_two (x y : Site) :
    MemLp (fun ω => B ω x y) 2 (iid μ) := by
  simpa using memLp_B hmax hν hrp x y (show (1 : ℝ) ≤ 2 by norm_num)

theorem memLp_B_horizontal (m : ℕ) :
    MemLp (fun ω => B ω 0 (m, -(m : ℤ))) 2 (iid μ) :=
  memLp_B_two hmax hν hrp _ _

end LPP.Profile
