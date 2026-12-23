module

public import LPP.Layer.Basic
public import LPP.LowerTail.DoubleSplit
public import LPP.LowerTail.Uniqueness
public import LPP.Shape.Expectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Layer scores, reversal and endpoint corrections, §7.1 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Layer
open LowerTail

variable {a b u : Site}

@[simp] theorem centeredArrival_nil (ω : Site → ℝ) (d q : ℝ) (a : Site) :
    (Path.nil a).centeredArrival ω d q = 0 := by simp [Path.centeredArrival]

/-- Count through the first entrance into the next row. The two
remaining weights telescope over successive groups of rows. -/
theorem centeredArrival_extendNorth (ω : Site → ℝ) (p q : ℝ) (π : Path a b) :
    π.extendNorth.centeredArrival ω (p-q) q =
      π.rowScore ω p q + ω (north b) - ω a := by
  rw [Path.rowScore_eq_centeredDeparture,Path.centeredArrival,Path.arrival_eq_departure,
    Path.centeredDeparture]
  simp only [layer,Int.cast_add]
  ring

/-- The unique geodesic works for every choice of the affine centering. -/
theorem ae_unique_arrival {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ) :
    ∀ᵐ ω ∂iid μ, ∀ (a b : Site), a ≤ b → ∀ d q : ℝ, ∃! π : Path a b,
      ∀ τ : Path a b, τ.centeredArrival ω d q ≤ π.centeredArrival ω d q := by
  filter_upwards [ae_unique_geodesic hμ] with ω h
  intro a b hab d q
  obtain ⟨π,hπ,huniq⟩ := h a b hab
  have he := (π.isGeodesic_iff_arrival ω).mp hπ
  refine ⟨π,fun τ => ?_,?_⟩
  · simp only [Path.centeredArrival]
    simp only [sub_le_sub_iff_right]
    exact (τ.arrival_le ω).trans he.symm.le
  · intro τ hτ
    apply huniq
    apply (τ.isGeodesic_iff_arrival ω).mpr
    refine le_antisymm (τ.arrival_le ω) ?_
    have hh := hτ π
    simp only [Path.centeredArrival,sub_le_sub_iff_right] at hh
    exact he.symm.le.trans hh

theorem step_neg (e : Step a b) : Step (-b) (-a) := by
  rcases e with rfl | rfl
  · left
    ext <;> simp [east]
  · right
    ext <;> simp [north]

/-- Reverse the order of visits while rotating every site by a half-turn. -/
def turn : {a b : Site} → Path a b → Path (-b) (-a)
  | _, _, .nil _ => .nil _
  | _, _, .cons e π => (turn π).append (.cons (step_neg e) (.nil _))

theorem turn_append (π : Path a u) (τ : Path u b) :
    turn (π.append τ) = (turn τ).append (turn π) := by
  induction π with
  | nil => exact (Path.append_nil _).symm
  | cons e π ih => rw [Path.append,turn,ih,turn,Path.append_assoc]

theorem turn_visits {π : Path a b} (hu : π.Visits u) : (turn π).Visits (-u) := by
  obtain ⟨τ,σ,rfl⟩ := hu
  exact ⟨turn σ,turn τ,turn_append τ σ⟩

theorem turn_departure (ω : Site → ℝ) (π : Path a b) :
    (turn π).departure (halfTurn 0 ω) = π.arrival ω := by
  induction π with
  | nil => rfl
  | cons e π ih => simp [turn,ih,halfTurn,add_comm]

theorem turn_rowScore (ω : Site → ℝ) (p q : ℝ) (π : Path a b) :
    (turn π).rowScore (halfTurn 0 ω) p q = π.rowScore ω p q := by
  rw [Path.rowScore,turn_departure,Path.rowScore,Path.arrival_eq_departure]
  simp only [halfTurn,zero_sub,neg_neg,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
  ring

theorem turn_centeredArrival (ω : Site → ℝ) (d q : ℝ) (π : Path a b) :
    (turn π).centeredArrival (halfTurn 0 ω) d q =
      π.centeredArrival ω d q + ω a - ω b := by
  have h := turn_rowScore ω (d+q) q π
  rw [Path.rowScore_eq_centeredArrival,Path.rowScore_eq_centeredArrival,
    add_sub_cancel_right] at h
  simp only [halfTurn,zero_sub,neg_neg] at h
  linarith only [h]

theorem shift_append (z : Site) (π : Path a u) (τ : Path u b) :
    (π.append τ).shift z = (π.shift z).append (τ.shift z) := by
  induction π with
  | nil => rfl
  | cons e π ih => rw [Path.append,Path.shift,ih,Path.shift,Path.append]

theorem shift_visits (z : Site) {π : Path a b} (hu : π.Visits u) :
    (π.shift z).Visits (u+z) := by
  obtain ⟨τ,σ,rfl⟩ := hu
  exact ⟨τ.shift z,σ.shift z,shift_append z τ σ⟩

theorem shift_rowScore (ω : Site → ℝ) (p q : ℝ) (z : Site) (π : Path a b) :
    (π.shift z).rowScore (translate (-z) ω) p q = π.rowScore ω p q := by
  have he : translate z (translate (-z) ω) = ω := by funext u; simp [translate]
  rw [Path.rowScore, Path.departure_shift, he, Path.rowScore]
  simp only [translate,add_neg_cancel_right,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

end LPP.Layer
