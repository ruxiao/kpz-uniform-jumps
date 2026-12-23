import SpatialLemmas

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- For arbitrary right step paths, each nonflat cell forces a distinct
actual jump in its half-open interval. -/
theorem spatial_grid_deficit (f : ℝ → ℝ) (hf : LocalJumpStep f) (z : ℕ → ℝ)
    (hz : Monotone z) (n : ℕ) :
    (n:ℝ) ≤ ((jumpPoints f (z 0) (z n)).ncard:ℝ) +
      ∑ j ∈ Finset.range n, if f (z j) = f (z (j+1)) then (1:ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : z n ≤ z (n+1) := hz (Nat.le_succ _)
    have hs : jumpPoints f (z 0) (z n) ⊆ jumpPoints f (z 0) (z (n+1)) :=
      fun _ he => ⟨⟨he.1.1,he.1.2.trans hl⟩,he.2⟩
    rw [Finset.sum_range_succ,Nat.cast_succ]
    by_cases he : f (z n) = f (z (n+1))
    · rw [ite_eq_left he]
      have h := Set.ncard_le_ncard hs (hf.jumps _ _)
      have h' : ((jumpPoints f (z 0) (z n)).ncard : ℝ) ≤
          ((jumpPoints f (z 0) (z (n+1))).ncard : ℝ) := by exact_mod_cast h
      linarith only [ih,h']
    · rw [ite_eq_right he]
      obtain ⟨x,hx,hc⟩ := hf.exists_jump hl he
      have hn : x ∉ jumpPoints f (z 0) (z n) :=
        fun h => (not_lt_of_ge h.1.2) hx.1
      have hx' : x ∈ jumpPoints f (z 0) (z (n+1)) :=
        ⟨⟨(hz (Nat.zero_le n)).trans hx.1.le,hx.2⟩,hc⟩
      have hi := Set.ncard_le_ncard (insert_subset hx' hs) (hf.jumps _ _)
      rw [Set.ncard_insert_of_notMem hn (hf.jumps _ _)] at hi
      have hi' : ((jumpPoints f (z 0) (z n)).ncard : ℝ) + 1 ≤
          ((jumpPoints f (z 0) (z (n+1))).ncard : ℝ) := by exact_mod_cast hi
      linarith only [ih,hi']

theorem spatial_grid_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ → ℝ) (hm : ∀ d, Measurable fun ω => U ω d)
    (hs : ∀ᵐ ω ∂μ, LocalJumpStep (U ω)) (z : ℕ → ℝ) (hz : Monotone z)
    (n : ℕ) (hn : 0 < n) (u : ℝ)
    (he : ∀ j < n, μ.real {ω | U ω (z j) = U ω (z (j+1))} ≤ u)
    (N : Ω → ℝ) (hN : ∀ᵐ ω ∂μ, ((jumpPoints (U ω) (z 0) (z n)).ncard:ℝ) ≤ N ω)
    (hi : Integrable N μ) :
    (n:ℝ) * (1-u) ≤ ∫ ω, N ω ∂μ ∧
    μ.real {ω | N ω < (n:ℝ)/2} ≤ 2*u := by
  let E := fun j => {ω | U ω (z j) = U ω (z (j+1))}
  have mE : ∀ j, MeasurableSet (E j) := fun j => measurableSet_eq_fun (hm _) (hm _)
  let Y : ℕ → Ω → ℝ := fun j => (E j).indicator 1
  let S := fun ω => ∑ j ∈ Finset.range n, Y j ω
  have hY : ∀ j ∈ Finset.range n, Integrable (Y j) μ :=
    fun j _ => (integrable_const (1:ℝ)).indicator (mE j)
  have hS : Integrable S μ := integrable_finsetSum _ hY
  have h0 : 0 ≤ᵐ[μ] S := ae_of_all _ fun ω =>
    Finset.sum_nonneg fun j _ => by simp [Y, Set.indicator]; split <;> norm_num
  have hsum : (∫ ω, S ω ∂μ) ≤ (n:ℝ)*u := by
    unfold S
    rw [integral_finsetSum _ hY]
    calc
      _ ≤ ∑ _j ∈ Finset.range n, u := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [show Y j = (E j).indicator 1 from rfl, integral_indicator_one (mE j)]
        exact he j (Finset.mem_range.mp hj)
      _ = _ := by simp
  have hb : ∀ᵐ ω ∂μ, (n : ℝ) ≤ N ω + S ω := by
    filter_upwards [hs,hN] with ω hω hNω
    have hh := spatial_grid_deficit (U ω) hω z hz n
    refine (le_trans ?_ (add_le_add_left hNω (S ω)))
    simpa only [S, Y, E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using hh
  constructor
  · have h := integral_mono_ae (integrable_const (n:ℝ)) (hi.add hS) hb
    rw [integral_const,probReal_univ,one_smul] at h
    simp only [Pi.add_apply, integral_add hi hS] at h
    linarith only [hsum,h]
  · have hsub : {ω | N ω < (n:ℝ)/2} ≤ᵐ[μ] {ω | (n:ℝ)/2 ≤ S ω} := by
      filter_upwards [hb] with ω hω
      intro hw
      linarith
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans ?_
    have h := (mul_meas_ge_le_integral_of_nonneg h0 hS ((n:ℝ)/2)).trans hsum
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)/2 by positivity)
    change (n:ℝ)/2 * μ.real {ω | (n:ℝ)/2 ≤ S ω} ≤ _
    linarith only [h]

#print axioms spatial_grid_bound
end KpzJumpAudit.FiniteLPP

