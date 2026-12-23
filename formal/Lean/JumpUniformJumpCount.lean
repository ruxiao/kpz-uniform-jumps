import JumpUniformJump
import JumpGridClosureMeasurable

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP
namespace UniformBusemannFamily
variable (F : UniformBusemannFamily) {a b : ℝ}

theorem JRight_count_measurable (x : LPP.Site) (a b : ℝ) :
    Measurable fun ω => jumpCount (F.JRight x ω) a b :=
  measurable_jumpCount _ (F.JRight_measurable_at x) a b

theorem JRight_count_eq : ∀ᵐ ω ∂iid uniformWeights, ∀ (x : LPP.Site) (a b : ℝ),
    jumpCount (F.JRight x ω) a b = (jumpPoints (F.JRight x ω) a b).ncard :=
  F.JRight_step.mono fun _ h x => (h x).jumpCount_eq

/-- On any deterministic sequence of dense grids, at every lattice point
the count for actual fixed-slope increments is eventually the exact number
of discontinuities of the right version. -/
theorem JRight_eventually_count (G : DenseJumpGrid a b) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ x : LPP.Site, ∀ᶠ n in atTop,
      gridChanges (G.len n) (G.z n) (fun d => F.J x d ω) =
        jumpCount (F.JRight x ω) a b := by
  refine ae_all_iff.mpr fun x => ?_
  have he : ∀ᵐ ω ∂iid uniformWeights, ∀ n,
      gridChanges (G.len n) (G.z n) (F.JRight x ω) =
        gridChanges (G.len n) (G.z n) (fun d => F.J x d ω) :=
    ae_all_iff.mpr fun n => gridChanges_congr_ae (iid uniformWeights) (F.JRight x)
      (fun ω d => F.J x d ω) (F.JRight_eq x) _ _
  filter_upwards [he, F.JRight_step, F.JRight_continuousAt x a] with ω h hs ha
  filter_upwards [(hs x).eventually_gridChanges_closed ha G] with n hn
  rw [← h, hn, (hs x).jumpCount_eq]

theorem JRight_tail_of_grid (hab : a ≤ b) (r C : ℝ)
    (h : ∀ (x : LPP.Site) (s : ℕ) (z : ℕ → Icc a b), Monotone z →
      (iid uniformWeights).real {ω | r ≤
        (((Finset.range s).filter fun j => F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card : ℝ)} ≤ C)
    (x : LPP.Site) :
    (iid uniformWeights).real {ω | r ≤ (jumpCount (F.JRight x ω) a b : ℝ)} ≤ C := by
  refine jumpCount_measureReal_le_of_grid (iid uniformWeights) (F.JRight x)
    (F.JRight_measurable_at x) (F.JRight_step.mono fun _ hω => hω x)
    (F.JRight_continuousAt x a) hab r C ?_
  intro n z hz
  refine le_trans (le_of_eq (measureReal_congr ?_)) (h x n z hz)
  filter_upwards [gridChanges_congr_ae (iid uniformWeights) (F.JRight x)
    (fun ω d => F.J x d ω) (F.JRight_eq x) n z] with ω he
  change (r ≤ (gridChanges n z (F.JRight x ω) : ℝ)) ↔
    (r ≤ (gridChanges n z (fun d => F.J x d ω) : ℝ))
  rw [he]

/-- Integrable number of jumps on every compact slope interval. The
bound on its expectation is common to all lattice vertices. -/
theorem JRight_count_expectation (hab : a ≤ b) :
    ∃ C : ℝ, ∀ x : LPP.Site,
      (∫⁻ ω, (jumpCount (F.JRight x ω) a b : ℝ≥0∞) ∂iid uniformWeights) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := F.J_grid_bound (uniform_birth_grid_estimate a b hab)
  refine ⟨C, fun x => jumpCount_lintegral_le_of_grid (iid uniformWeights) (F.JRight x)
    (F.JRight_measurable_at x) (F.JRight_step.mono fun _ hω => hω x)
    (F.JRight_continuousAt x a) hab (fun k => (k:ℝ≥0∞)) _ ?_⟩
  intro n z hz
  have he := gridChanges_congr_ae (iid uniformWeights) (F.JRight x)
    (fun ω d => F.J x d ω) (F.JRight_eq x) n z
  calc
    _ = ∫⁻ ω, (gridChanges n z (fun d => F.J x d ω) : ℝ≥0∞) ∂iid uniformWeights :=
      lintegral_congr_ae (he.mono fun _ h => congrArg Nat.cast h)
    _ ≤ _ := (gridChanges_lintegral _ _ _ _ (F.J_measurable x)).trans_le
      (ENNReal.ofReal_le_ofReal (hC x n z hz))

#print axioms JRight_count_measurable
#print axioms JRight_count_eq
#print axioms JRight_eventually_count
#print axioms JRight_tail_of_grid
#print axioms JRight_count_expectation
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
