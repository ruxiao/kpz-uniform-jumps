module

public import LPP.Layer.Geometry
public import LPP.Layer.Kernel
public import LPP.Layer.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Half-turn of a centered kernel and the unit input error, pp. 90–91 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Layer
open LowerTail

variable {i j a b : Site} {s T : ℤ} {v c W R : ℝ}

/-- Half-turn swaps the counted endpoint. -/
theorem arrival_turn (ω : Site → ℝ) (h : i ≤ a) :
    arrival (halfTurn 0 ω) (neg_le_neg h) = passage ω h := by
  apply le_antisymm
  · obtain ⟨π,hπ⟩ := exists_arrival_geodesic (halfTurn 0 ω) (neg_le_neg h)
    have ht := (turn π).departure_le ω
    have he : halfTurn 0 (halfTurn 0 ω) = ω := by funext u; simp [halfTurn]
    rw [← he, turn_departure, hπ, he] at ht
    simpa only [neg_neg] using ht
  · obtain ⟨π,hπ⟩ := exists_geodesic ω h
    have ht := (turn π).arrival_le (halfTurn 0 ω)
    rw [Path.arrival_eq_departure, turn_departure, Path.arrival_eq_departure, hπ] at ht
    simp only [halfTurn,zero_sub,neg_neg] at ht
    exact (show passage ω h = passage ω h + ω a - ω i + ω i - ω a by ring).le.trans ht

theorem arrival_halfTurn (ω : Site → ℝ) (h : i ≤ a) :
    arrival (halfTurn 0 ω) h = passage ω (neg_le_neg h) := by
  simpa only [neg_neg] using arrival_turn ω (neg_le_neg h)

theorem K_turn (ω : Site → ℝ) (d q : ℝ) (h : i ≤ a) :
    K (halfTurn 0 ω) d q (neg_le_neg h) = K ω d q h + ω i - ω a := by
  rw [K,K,arrival_turn ω h,arrival_eq_passage]
  simp only [layer_neg,Prod.fst_neg,Int.cast_neg]
  ring

theorem input_error (ω : Site → ℝ) (d q : ℝ) (hω : ∀ u, ω u ∈ Icc (0:ℝ) 1)
    (hi : i ≤ a) (hj : j ≤ a) :
    |K ω d q hi - K ω d q hj| ≤
      |K (halfTurn 0 ω) d q (neg_le_neg hi) - K (halfTurn 0 ω) d q (neg_le_neg hj)| + 1 := by
  rw [K_turn ω d q hi,K_turn ω d q hj]
  have he : |ω i - ω j| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith only [(hω i).1,(hω i).2,(hω j).1,(hω j).2])
  have hh := abs_sub (K ω d q hi + ω i - ω a - (K ω d q hj + ω j - ω a)) (ω i - ω j)
  rw [show K ω d q hi + ω i - ω a - (K ω d q hj + ω j - ω a) - (ω i - ω j) =
      K ω d q hi - K ω d q hj by ring] at hh
  exact hh.trans (add_le_add le_rfl he)

theorem inWindow.turn (h : inWindow v c W R s T a) :
    inWindow v (-c) W R (-(s+T)) T (-a) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  exact ⟨by rw [layer_neg]; omega,by rw [layer_neg]; omega,by rwa [x_neg,abs_neg]⟩

theorem same_layer_northwest (h : layer i = layer j) (hij : i.1 ≤ j.1) :
    Northwest i j := ⟨hij,by unfold layer at h; omega⟩

theorem same_layer_eq (h : layer i = layer j) (hij : i.1 = j.1) :
    i = j := Prod.ext hij (by unfold layer at h; omega)

end LPP.Layer
