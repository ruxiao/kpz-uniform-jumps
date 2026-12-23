module

public import LPP.LowerTail.Marks
import Mathlib.Tactic.Linarith

/-!
# The common terminal column along a free optimal path

Proved under (B), p. 40. Splitting a path at a visit gives a departure
score before the visited vertex and a row score from that vertex onward.
Any better continuation would improve the original free path. The
uniqueness of the free terminal therefore identifies all the marks,
including that of the last vertex.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP

variable {x y z : Site}

/-- Splitting is allowed at either endpoint. -/
theorem Path.split_at_visit (a : Path x y) (hz : z ∈ insert y a.departureSites) :
    ∃ b : Path x z, ∃ c : Path z y, a = b.append c := by
  rw [Finset.mem_insert] at hz
  rcases hz with rfl | hz
  · exact ⟨a, .nil _, a.append_nil.symm⟩
  induction a with
  | nil => simp [departureSites] at hz
  | cons e a ih =>
    rw [departureSites, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact ⟨.nil _, .cons e a, rfl⟩
    obtain ⟨b, c, rfl⟩ := ih hz
    exact ⟨.cons e b, c, rfl⟩

theorem Path.rowScore_append_at_vertex (ω : Site → ℝ) (p q : ℝ)
    (b : Path x z) (c : Path z y) :
    (b.append c).rowScore ω p q = b.centeredDeparture ω p q + c.rowScore ω p q := by
  simp only [Path.rowScore, Path.centeredDeparture, Path.departure_append]
  linarith

namespace LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ}

theorem terminalColumn_zero (p q : ℝ) (hm : 0 < m) (ω : Site → ℝ) :
    terminalColumn p q m 0 ω = ↑(freeTerminal p q hm ω) := by
  have ht : translate 0 ω = ω := by funext x; simp [translate]
  simp [terminalColumn, hm, ht]

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
include hμ hp

/-- Identify the free terminal for an arbitrary start in the slab. -/
theorem ae_terminalColumn_optimal (m : ℤ) :
    ∀ᵐ ω ∂iid μ, ∀ (z : Site) (hz : z.2 < m) (y : Site) (a : Path z y),
      y.2 = m - 1 →
      a.rowScore ω p (price μ p) = freeScore p (price μ p) (sub_pos.mpr hz) (translate z ω) →
      terminalColumn p (price μ p) m z ω = y.1 := by
  refine ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun hz ↦ ?_
  have ht := (iid_translate μ z).quasiMeasurePreserving
  have hh := sub_pos.mpr hz
  filter_upwards [ht.ae (freeTerminal_unique hμ hp hh), ae_unique_free_piece hμ hp]
    with ω hu hf
  intro y a hy ha
  have hy' : y.2 = z.2 + (m - z.2) - 1 := by omega
  obtain ⟨b, hb⟩ := exists_optimal_piece ω p (price μ p) a.le
  have he : freeScore p (price μ p) hh (translate z ω) = rowValue ω p (price μ p) a.le :=
    le_antisymm (ha.symm.trans_le (a.rowScore_le _ _ _))
      (hb.symm.trans_le ((hf z _ hh).1 y b hy'))
  rw [rowValue_translate ω _ _ hh a.le hy'] at he
  have hk := (hu (y.1 - z.1).toNat).mp (by
    simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr a.le.1)] using he)
  rw [terminalColumn, dite_eq_left hz, ← hk, Int.toNat_of_nonneg (sub_nonneg.mpr a.le.1)]
  omega

/-- Every suffix of an optimal free piece is optimal for the remaining rows. -/
theorem ae_free_suffix (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∀ (z : Site) (hz : z.2 < m) (y : Site) (b : Path 0 z) (c : Path z y),
      y.2 = m - 1 → (b.append c).rowScore ω p (price μ p) = freeScore p (price μ p) hm ω →
      c.rowScore ω p (price μ p) = freeScore p (price μ p) (sub_pos.mpr hz) (translate z ω) := by
  filter_upwards [ae_unique_free_piece hμ hp] with ω hf
  intro z hz y b c hy ha
  obtain ⟨hle, ⟨⟨t, d⟩, ⟨ht, hd⟩, -⟩⟩ := hf z _ (sub_pos.mpr hz)
  refine le_antisymm (hle y c (by omega)) ?_
  have ht' : t.2 = m - 1 := by
    change t.2 = z.2 + (m - z.2) - 1 at ht
    omega
  have hb := (hf 0 m hm).1 t (b.append d) (by simpa using ht')
  have h₀ : translate 0 ω = ω := by funext x; simp [translate]
  rw [h₀, ← ha, Path.rowScore_append_at_vertex, Path.rowScore_append_at_vertex,
    add_le_add_iff_left] at hb
  exact hd.symm.trans_le hb

/-- One almost-sure event for all optimal paths and all their visited sites. -/
theorem ae_terminalColumn_on_path (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∀ (y : Site) (a : Path 0 y), y.2 = m - 1 →
      a.rowScore ω p (price μ p) = freeScore p (price μ p) hm ω →
      ∀ z ∈ insert y a.departureSites,
        terminalColumn p (price μ p) m z ω = ↑(freeTerminal p (price μ p) hm ω) := by
  filter_upwards [ae_terminalColumn_optimal hμ hp m, ae_free_suffix hμ hp hm] with ω ht hs
  intro y a hy ha z hz
  have h₀ : translate 0 ω = ω := by funext x; simp [translate]
  have he := ht 0 hm y a hy (by simpa only [h₀, Prod.snd_zero, sub_zero] using ha)
  rw [terminalColumn_zero p _ hm] at he
  obtain ⟨b, c, rfl⟩ := a.split_at_visit hz
  have hmz : z.2 < m := by have := c.le.2; omega
  exact (ht z hmz y c hy (hs z hmz y b c hy ha)).trans he.symm

theorem ae_mark_on_path (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∀ (y : Site) (a : Path 0 y), y.2 = m - 1 →
      a.rowScore ω p (price μ p) = freeScore p (price μ p) hm ω →
      ∀ (E : Finset ℤ), (freeTerminal p (price μ p) hm ω : ℤ) ∈ E →
      ∀ z ∈ insert y a.departureSites, mark p (price μ p) m E z ω = 1 := by
  filter_upwards [ae_terminalColumn_on_path hμ hp hm] with ω ht
  intro y a hy ha E he z hz
  rw [mark, ht y a hy ha z hz, ite_eq_left he]

end LowerTail
end LPP
