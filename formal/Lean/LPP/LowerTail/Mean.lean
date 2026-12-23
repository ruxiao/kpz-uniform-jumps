module

public import LPP.LowerTail.Window
public import LPP.Shape.Concentration
import Mathlib.Tactic.Linarith

/-!
# Expected score on a finite window, p. 37

Proved. Repeat the window of width `N` and height `m` a total of `n` times.
Rounding the final column up to a multiple of `n` costs at most `n * |p|`.
After division by `n`, only a fixed finite family of rays is needed for
the shape limit. The resulting upper bound `|p|` on the expected score is
independent of the window, so a second application of superadditivity
removes the rounding error.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ}

private theorem direction (hm : 0 < m) (i : ℕ) : (0 : Site) ≤ ((i : ℤ),m) :=
  ⟨Int.natCast_nonneg _,hm.le⟩

private noncomputable def rayError (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : 0 < m) (i n : ℕ) (ω : Site → ℝ) : ℝ :=
  |passage ω (nsmul_nonneg (direction hm i) n) / n - Shape.g μ (direction hm i)|

private theorem integrable_rayError (hμ : ConditionB μ) (hm : 0 < m) (i n : ℕ) :
    Integrable (rayError μ hm i n) (iid μ) :=
  (((hμ.integrable_passage (nsmul_nonneg (direction hm i) n)).div_const (n : ℝ)).sub
    (integrable_const (Shape.g μ (direction hm i)))).abs

private theorem mean_rayError (hμ : ConditionB μ) (hm : 0 < m) (i : ℕ) :
    Tendsto (fun n => ∫ ω, rayError μ hm i n ω ∂iid μ) atTop (𝓝 0) := by
  have hb (n : ℕ) : ∀ᵐ ω ∂iid μ, ‖rayError μ hm i n ω‖ ≤ (layer ((i,m) : Site) : ℝ) := by
    filter_upwards [hμ.ae_weights] with ω hw
    have hg := Shape.shape_mem_Icc hμ (direction hm i)
    have hp := passage_mem_Icc hw (nsmul_nonneg (direction hm i) n)
    have hu : passage ω (nsmul_nonneg (direction hm i) n) / n ≤
        (layer ((i,m) : Site) : ℝ) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simpa using hg.1.trans hg.2
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
      simpa [layer, nsmul_eq_mul, mul_add] using hp.2
    have hl := div_nonneg hp.1 (Nat.cast_nonneg n)
    rw [rayError, Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith only [hg.1, hg.2, hl, hu]
  have ht : ∀ᵐ ω ∂iid μ, Tendsto (fun n => rayError μ hm i n ω) atTop (𝓝 0) := by
    filter_upwards [Shape.rayLimits_of_conditionB hμ] with ω hω
    have h := (hω 0 _ (direction hm i)).sub_const (Shape.g μ (direction hm i))
    simpa only [Shape.score, zero_add, rayError, sub_self, abs_zero] using h.abs
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := rayError μ hm i) (f := fun _ => (0 : ℝ)) (fun _ => (layer ((i,m) : Site) : ℝ))
    (fun n => (integrable_rayError hμ hm i n).aestronglyMeasurable)
    (integrable_const _) hb ht

private theorem round_up {j n N : ℕ} (hn : 0 < n) (hj : j ≤ n * N) :
    ∃ i ∈ Finset.range (N+2), j ≤ n * i ∧ n * i ≤ j + n := by
  refine ⟨j / n + 1, Finset.mem_range.mpr ?_, (Nat.lt_mul_div_succ j hn).le, ?_⟩
  · have h : j / n < N + 1 := by
      rw [Nat.div_lt_iff_lt_mul hn, Nat.add_mul, Nat.one_mul, Nat.mul_comm N n]
      omega
    omega
  · rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le j n) _

private theorem rounded_score_le (p q : ℝ)
    (hs : ∀ {u : Site} (hu : 0 ≤ u), Shape.g μ hu ≤ p * u.1 + q * u.2)
    (hm : 0 < m) {n i j : ℕ} (hn : 0 < n)
    (hl : j ≤ n * i) (hu : n * i ≤ j + n)
    {ω : Site → ℝ} (hw : ∀ y, ω y ∈ Set.Icc (0 : ℝ) 1) :
    endpointValue ω p q (mul_pos (Int.natCast_pos.mpr hn) hm) (Int.natCast_nonneg j) / n ≤
      |p| + rayError μ hm i n ω := by
  have hnm := mul_pos (Int.natCast_pos.mpr hn) hm
  have h : (0 : Site) ≤ ((j : ℤ), (n : ℤ) * m - 1) :=
    ⟨Int.natCast_nonneg _, by change 0 ≤ (n : ℤ) * m - 1; omega⟩
  have h' : (0 : Site) ≤ ((j : ℤ), (n : ℤ) * m) := ⟨Int.natCast_nonneg _, hnm.le⟩
  have k : ((j, (n : ℤ) * m) : Site) ≤ n • ((i,m) : Site) := by
    simp [Prod.le_def]
    exact_mod_cast hl
  have hp : endpointValue ω p q hnm (Int.natCast_nonneg j) ≤
      passage ω h' - p * j - q * ((n : ℝ) * m) := by
    simpa [endpointValue, rowValue, north] using rowValue_le_passage ω p q h
  have hm' := passage_mono_end (fun v => (hw v).1) h' k
  have hl' : (j : ℝ) ≤ n * (i : ℝ) := by exact_mod_cast hl
  have hu' : (n : ℝ) * i ≤ j + n := by exact_mod_cast hu
  have hcost := mul_le_mul (le_abs_self p) (show (n : ℝ) * i - j ≤ n by linarith)
    (sub_nonneg.mpr hl') (abs_nonneg _)
  have hshape : Shape.g μ (direction hm i) ≤ p * i + q * m := by
    simpa using hs (direction hm i)
  unfold rayError
  refine le_trans ?_ (add_le_add (le_refl _) (le_abs_self _))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← add_sub_assoc, le_sub_iff_add_le]
  field_simp
  linarith only [hp, hm', hcost, mul_le_mul_of_nonneg_right hshape hn'.le]

private theorem windowMean_le_price (hμ : ConditionB μ) (p q : ℝ)
    (hs : ∀ {u : Site} (hu : 0 ≤ u), Shape.g μ hu ≤ p * u.1 + q * u.2)
    (hm : 0 < m) (N : ℕ) : windowMean μ p q hm N ≤ |p| := by
  let S := Finset.range (N+2)
  have ht : Tendsto (fun n => |p| + ∑ i ∈ S, ∫ ω, rayError μ hm i n ω ∂iid μ)
      atTop (𝓝 |p|) := by
    simpa only [Finset.sum_const_zero, add_zero] using
      (tendsto_finsetSum S (fun i _ => mean_rayError hμ hm i)).const_add |p|
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hnm := mul_pos (Int.natCast_pos.mpr hn) hm
  have hsum : Integrable (fun ω => ∑ i ∈ S, rayError μ hm i n ω) (iid μ) :=
    integrable_finsetSum S (fun i _ => integrable_rayError hμ hm i n)
  calc
    _ ≤ windowMean μ p q hnm (n * N) / n := by
      rw [le_div_iff₀ hn', mul_comm]
      exact windowMean_mul hμ p q hm N hn
    _ = ∫ ω, windowValue ω p q hnm (n * N) / n ∂iid μ := (integral_div _ _).symm
    _ ≤ ∫ ω, |p| + ∑ i ∈ S, rayError μ hm i n ω ∂iid μ := by
      apply integral_mono_ae ((integrable_window hμ p q hnm (n * N)).div_const _)
        ((integrable_const _).add hsum)
      filter_upwards [hμ.ae_weights] with ω hw
      change windowValue ω p q hnm (n * N) / n ≤ |p| + ∑ i ∈ S, rayError μ hm i n ω
      obtain ⟨j,hj,he⟩ := window_attained ω p q hnm (n*N)
      obtain ⟨i,hi,hl,hu⟩ := round_up hn hj
      rw [he]
      exact (rounded_score_le p q hs hm hn hl hu hw).trans
        (add_le_add le_rfl (Finset.single_le_sum (f := fun i => rayError μ hm i n ω)
          (fun _ _ => abs_nonneg _) hi))
    _ = _ := by
      rw [integral_add (integrable_const _) hsum, integral_const, probReal_univ,
        one_smul, integral_finsetSum _ (fun i _ => integrable_rayError hμ hm i n)]

/-- Proved. The finite-window version of the second assertion of (3.4).
Only the lattice support inequalities are required. -/
theorem windowMean_nonpos (hμ : ConditionB μ) (p q : ℝ)
    (hs : ∀ {u : Site} (hu : 0 ≤ u), Shape.g μ hu ≤ p * u.1 + q * u.2)
    (hm : 0 < m) (N : ℕ) : windowMean μ p q hm N ≤ 0 := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (|p| / windowMean μ p q hm N)
  have hn' : 0 < n := Nat.cast_pos.mp ((div_nonneg (abs_nonneg p) h.le).trans_lt hn)
  rw [div_lt_iff₀ h] at hn
  exact hn.not_ge ((windowMean_mul hμ p q hm N hn').trans (windowMean_le_price hμ p q hs _ _))

end LPP.LowerTail
