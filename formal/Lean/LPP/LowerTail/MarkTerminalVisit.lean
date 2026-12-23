module

public import LPP.LowerTail.MarkTerminal
public import LPP.LowerTail.VisitEvent
public import LPP.LowerTail.PathMass
public import LPP.LowerTail.MarkSum

/-!
# Visit rewards on the selected free path

Proved under (B), pp. 40–41. On the event that the terminal belongs to
the chosen set of columns and the score belongs to the open interval,
the visit reward equals the Stein weight at each vertex on the optimal
path. Outside the exceptional event for the initial path mass, the sum
of these rewards on the first antidiagonals is therefore at least `c m`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP

theorem Path.visits_iff_mem_insert {x y z : Site} (a : Path x y) :
    a.Visits z ↔ z ∈ insert y a.departureSites := by
  refine ⟨?_, a.split_at_visit⟩
  rintro ⟨b, c, rfl⟩
  rw [Path.departureSites_append, Finset.mem_insert, Finset.mem_union]
  cases c with
  | nil => exact Or.inl rfl
  | cons e c => exact Or.inr (Or.inr (Finset.mem_insert_self _ _))

namespace LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {m : ℤ}
  (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
include hμ hp

theorem ae_terminalColumn_of_visit (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∀ z : Site, ω ∈ visit p (price μ p) hm z →
      terminalColumn p (price μ p) m z ω = ↑(freeTerminal p (price μ p) hm ω) := by
  filter_upwards [ae_terminalColumn_on_path hμ hp hm] with ω hω
  rintro z ⟨y, a, hy, ha, hz⟩
  exact hω y a hy ha z hz

theorem ae_mark_of_visit (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∀ z : Site, ω ∈ visit p (price μ p) hm z →
      ∀ E : Finset ℤ, (freeTerminal p (price μ p) hm ω : ℤ) ∈ E →
        mark p (price μ p) m E z ω = 1 := by
  filter_upwards [ae_terminalColumn_of_visit hμ hp hm] with ω ht
  intro z hz E he
  rw [mark, ht z hz, ite_eq_left he]

theorem ae_visitReward_of_visit (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∀ (E : Finset ℤ) (a b : ℝ), (freeTerminal p (price μ p) hm ω : ℤ) ∈ E →
      freeScore p (price μ p) hm ω ∈ Ioo a b →
      ∀ z : Site, ω ∈ visit p (price μ p) hm z →
        visitReward hμ p (price μ p) hm E z a b ω = hμ.steinTau (ω z) := by
  filter_upwards [ae_mark_of_visit hμ hp hm] with ω ht
  intro E a b he hf z hz
  have hx : ω ∈ visit p (price μ p) hm z ∩ freeScore p (price μ p) hm ⁻¹' Ioo a b := ⟨hz, hf⟩
  rw [visitReward, indicator_of_mem hx, ht z hz E he, one_mul]

/-- The pathwise lower bound on the right-hand side of the integration
identity, simultaneous in the interval and the terminal set. -/
theorem ae_visitReward_mass (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∀ (E : Finset ℤ) (a b c : ℝ), (freeTerminal p (price μ p) hm ω : ℤ) ∈ E →
      freeScore p (price μ p) hm ω ∈ Ioo a b → ω ∉ pathMassBad hμ m c →
      c * m ≤ ∑ z ∈ markSites m, visitReward hμ p (price μ p) hm E z a b ω := by
  filter_upwards [ae_visitReward_of_visit hμ hp hm, ae_unique_free_piece hμ hp] with ω hr hu
  intro E a b c he hf hgood
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, -⟩ := (hu 0 m hm).2
  have h₀ : translate 0 ω = ω := by funext x; simp [translate]
  have hy' : y.2 = m - 1 := by simpa using hy
  have ht' : t.rowScore ω p (price μ p) = freeScore p (price μ p) hm ω := by
    simpa only [h₀] using ht
  refine pathMass_le_sum hμ hm hgood t hy'
    (fun _ _ h₁ h₂ h₃ h₄ ↦ mem_markSites.mpr ⟨h₁, h₂, h₃, h₄⟩)
    (fun _ _ ↦ visitReward_nonneg ..) ?_
  intro z _ hz
  exact (hr E a b he hf z ⟨y, t, hy', ht', t.visits_iff_mem_insert.mp hz⟩).ge

end LowerTail
end LPP
