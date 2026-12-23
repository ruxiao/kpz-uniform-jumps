module

public import LPP.LowerTail.ShortMedian
import Mathlib.Tactic.Linarith

/-!
# Marking a vertex according to its terminal, p. 40

The terminal is the first maximizer in the translated slab. Its value
depends only on weights strictly later than the starting antidiagonal,
even when there are ties. The arbitrary fallback beyond the slab never
contributes to the sum of marks.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ}
  {ω η : Site → ℝ} {z v : Site}

theorem layer_strict {x y : Site} (h : x < y) : layer x < layer y := by
  have hn := h.ne
  have ha := h.le.1
  have hb := h.le.2
  unfold layer
  by_contra hc
  exact hn (Prod.ext (by omega) (by omega))

theorem freeTerminal_congr_future (p q : ℝ) (hm : 0 < m)
    (he : ∀ v : Site, 0 < v → ω v = η v) :
    freeTerminal p q hm ω = freeTerminal p q hm η := by
  have hEq (n : ℕ) : endpointValue ω p q hm (Int.natCast_nonneg n) =
      endpointValue η p q hm (Int.natCast_nonneg n) + (ω 0 - η 0) := by
    have h : (0 : Site) ≤ ((n : ℤ), m-1) := ⟨Int.natCast_nonneg n, by change 0 ≤ m-1; omega⟩
    have hh : arrival ω h = arrival η h :=
      le_antisymm (arrival_mono_on _ fun v hv _ => (he v hv).le)
        (arrival_mono_on _ fun v hv _ => (he v hv).ge)
    rw [arrival_eq_passage, arrival_eq_passage] at hh
    unfold endpointValue rowValue
    linarith only [hh]
  unfold freeTerminal
  simp only [hEq,add_le_add_iff_right]

def terminalColumn (p q : ℝ) (m : ℤ) (z : Site) (ω : Site → ℝ) : ℤ :=
  if hz : z.2 < m then z.1 + freeTerminal p q (sub_pos.mpr hz) (translate z ω)
  else z.1

theorem measurable_terminalColumn (p q : ℝ) (m : ℤ) (z : Site) :
    Measurable (terminalColumn p q m z) := by
  unfold terminalColumn
  split
  next hz =>
    have ht : Measurable (translate z) := by unfold translate; fun_prop
    exact (measurable_of_countable (fun n : ℕ => z.1+(n : ℤ))).comp
      ((measurable_freeTerminal p q (sub_pos.mpr hz)).comp ht)
  · exact measurable_const

theorem terminalColumn_congr (p q : ℝ) (m : ℤ)
    (he : ∀ x, layer z < layer x → ω x = η x) :
    terminalColumn p q m z ω = terminalColumn p q m z η := by
  unfold terminalColumn
  split
  next hz =>
    have h0 : freeTerminal p q (sub_pos.mpr hz) (translate z ω) =
        freeTerminal p q (sub_pos.mpr hz) (translate z η) := by
      apply freeTerminal_congr_future
      exact fun v hv => he (v+z) (layer_strict (lt_add_of_pos_left z hv))
    rw [h0]
  · rfl

def mark (p q : ℝ) (m : ℤ) (E : Finset ℤ) (z : Site) (ω : Site → ℝ) : ℝ :=
  if terminalColumn p q m z ω ∈ E then 1 else 0

theorem measurable_mark (p q : ℝ) (m : ℤ) (E : Finset ℤ) (z : Site) :
    Measurable (mark p q m E z) := by
  exact Measurable.ite ((measurable_terminalColumn p q m z) E.measurableSet)
    measurable_const measurable_const

theorem mark_mem (p q : ℝ) (m : ℤ) (E : Finset ℤ) (z : Site) (ω : Site → ℝ) :
    mark p q m E z ω ∈ Icc (0 : ℝ) 1 := by
  unfold mark
  split <;> simp

theorem mark_resample (p q : ℝ) (m : ℤ) (E : Finset ℤ) (hle : layer v ≤ layer z)
    (ω : Site → ℝ) (a : ℝ) :
    mark p q m E z (resample v (ω,a)) = mark p q m E z ω := by
  unfold mark
  have he : terminalColumn p q m z (resample v (ω,a)) = terminalColumn p q m z ω :=
    terminalColumn_congr _ _ _ fun x hx => Function.update_of_ne
      (show x ≠ v from fun h => (h ▸ hx : layer z < layer v).not_ge hle) _ _
  rw [he]

end LPP.LowerTail
