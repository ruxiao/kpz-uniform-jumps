import JumpTubeGridSumFine
import JumpTubeGridSumRefine
import JumpUniformJumpStretched

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (F : UniformBusemannFamily)
    (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- A single-window estimate on fine disjoint tilt intervals suffices for
all finite monotone grids, uniformly over sites and over mesh size. -/
theorem tubeGridTail_of_age (hab : a ≤ b) (hBm : 0 < Bm) (h : TubeAgeGridTail f) :
    ∃ (p₀ m : ℕ) (D K c : ℝ), 0 < m ∧ 0 < D ∧ 0 < K ∧ 0 < c ∧
      ∀ p : ℕ, p₀ ≤ p → ∀ (x : LPP.Site) (s : ℕ) (z : ℕ → Icc a b), Monotone z →
      (LPP.iid LPP.uniformWeights).real {ω | D*((p:ℝ)+1)^m ≤
        (((Finset.range s).filter fun j => F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card : ℝ)}
        ≤ K * Real.exp (-c*p) := by
  obtain ⟨p₀, m, D, K, c, hm, hD, hK, hc, hf⟩ := tubeGridFine_of_age f hab hBm h
  refine ⟨p₀, m, D, K, c, hm, hD, hK, hc, ?_⟩
  intro p hp
  obtain ⟨ε, hε, hfin⟩ := hf p hp
  exact tubeGrid_transfer F f ε _ _ hε hfin

/-- Passing to the exact right-continuous jump count preserves a stretched
exponential tail and gives integrability of all nonnegative real powers. -/
theorem tubeJump_stretched_of_age (hab : a ≤ b) (hBm : 0 < Bm) (h : TubeAgeGridTail f) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧ ∀ x : LPP.Site,
      (∀ t : ℝ, 0 ≤ t → (LPP.iid LPP.uniformWeights).real
        {ω | t ≤ (jumpCount (F.JRight x ω) a b : ℝ)} ≤ C * Real.exp (-γ*t^β)) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable
        (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)^q) (LPP.iid LPP.uniformWeights) := by
  obtain ⟨p₀, m, D, K, c, hm, hD, hK, hc, hgrid⟩ := tubeGridTail_of_age F f hab hBm h
  exact F.JRight_stretched_of_grid hab p₀ m hm hD hK.le hc hgrid

#print axioms tubeGridTail_of_age
#print axioms tubeJump_stretched_of_age
end KpzJumpAudit.FiniteLPP
