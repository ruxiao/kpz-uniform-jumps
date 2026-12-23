module

public import LPP.Shape.StrictMoments
public import LPP.Shape.Symmetry
public import LPP.Paths.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The shape leaves both axes with infinite slope

Proved on p. 30 under (B). Two paths take the north step first or last.
Their scores after the common departure are independent, with the same
mean and variance. The gain over one prescribed path is at least half
the expected absolute difference of these scores. This gives the
square-root gain and forces both coefficients of every majorizing plane
to exceed the mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

noncomputable section

namespace LPP

variable {x y z w v : Site} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Path.bounds_of_mem_departureSites (p : Path x y) (hv : v ∈ p.departureSites) :
    x ≤ v ∧ v ≤ y := by
  induction p with
  | nil => simp [departureSites] at hv
  | cons e p ih =>
    rw [departureSites, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact ⟨le_rfl, e.le.trans p.le⟩
    · exact ⟨e.le.trans (ih hv).1, (ih hv).2⟩

theorem Path.departureSites_append (p : Path x y) (q : Path y z) :
    (p.append q).departureSites = p.departureSites ∪ q.departureSites := by
  induction p with
  | nil => simp [departureSites]
  | cons e p ih => rw [append, departureSites, departureSites, ih, Finset.insert_union]

private theorem disjoint_rows (p : Path x y) (q : Path z w) (hyz : y.2 < z.2) :
    Disjoint p.extendNorth.departureSites q.departureSites := by
  refine Finset.disjoint_left.mpr fun v hp hq ↦ ?_
  have h₁ : v.2 ≤ y.2 := by
    rw [Path.extendNorth, Path.departureSites_append, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact (p.bounds_of_mem_departureSites hp).2.2
    · have : v = y := by simpa [Path.departureSites] using hp
      exact this.le.2
  exact hyz.not_ge ((q.bounds_of_mem_departureSites hq).1.2.trans h₁)

namespace Shape

variable (hμ : ConditionB μ)

include hμ

private theorem two_paths_lower (e₁ : Step x y) (e₂ : Step x z)
    (p : Path y w) (q : Path z w) :
    ((layer w - layer x : ℤ) : ℝ) * (∫ r, r ∂μ) +
      (∫ ω, |p.departure ω - q.departure ω| ∂iid μ) / 2 ≤
        meanPassage μ (e₁.le.trans p.le) := by
  let a := Path.cons e₁ p
  let b := Path.cons e₂ q
  have ha := hμ.integrable_departure a
  have hb := hμ.integrable_departure b
  have hd : Integrable (fun ω ↦ |p.departure ω - q.departure ω|) (iid μ) :=
    ((hμ.integrable_departure p).sub (hμ.integrable_departure q)).abs
  have hsum : Integrable (fun ω ↦ a.departure ω + b.departure ω) (iid μ) := ha.add hb
  have hL := hμ.integrable_passage a.le
  have h : (∫ ω, a.departure ω + b.departure ω + |p.departure ω - q.departure ω| ∂iid μ)
      ≤ ∫ ω, 2 * passage ω a.le ∂iid μ := by
    refine integral_mono (hsum.add hd) (hL.const_mul _) fun ω ↦ ?_
    have he : p.departure ω - q.departure ω = a.departure ω - b.departure ω := by
      simp [a, b]
    change a.departure ω + b.departure ω + |p.departure ω - q.departure ω| ≤ _
    rw [he, ← le_sub_iff_add_le', abs_le]
    constructor <;> linarith only [a.departure_le ω, b.departure_le ω]
  rw [integral_add hsum hd, integral_add ha hb, integral_const_mul,
    a.integral_departure hμ, b.integral_departure hμ] at h
  unfold meanPassage
  linarith only [h]

/-- The gain from choosing between the two extreme paths in a strip. -/
theorem shape_near_axis :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ((n : ℝ) + 1) * (∫ x, x ∂μ) + c * √(n : ℝ) ≤
      g μ (show 0 ≤ ((n : ℤ), (1 : ℤ)) by simp [Prod.le_def]) := by
  obtain ⟨c, hc, h⟩ := abs_moment_lower (P := iid μ) hμ.variance_pos
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro n
  have hu : 0 ≤ ((n : ℤ), (1 : ℤ)) := by simp [Prod.le_def]
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [layer] using mean_le_shape hμ hu
  have h₁ : Step 0 (1, 0) := Or.inl rfl
  have h₂ : Step 0 (0, 1) := Or.inr rfl
  obtain ⟨p⟩ := Path.nonempty_iff.mpr
    (show ((1 : ℤ), (0 : ℤ)) ≤ ((n : ℤ), (0 : ℤ)) from ⟨by omega, le_rfl⟩)
  obtain ⟨q⟩ := Path.nonempty_iff.mpr
    (show ((0 : ℤ), (1 : ℤ)) ≤ ((n : ℤ), (1 : ℤ)) by simp [Prod.le_def])
  have hd := disjoint_rows p q zero_lt_one
  have hp : p.extendNorth.length = n := by
    apply Int.ofNat_inj.mp
    rw [Path.length_eq]
    simp [north, layer]
  have hq : q.length = n := by
    apply Int.ofNat_inj.mp
    rw [Path.length_eq]
    simp [layer]
  have hmg := p.extendNorth.subgaussian_departure_sub hμ q hd (hp.trans hq.symm)
  rw [hp] at hmg
  have hv := p.extendNorth.variance_departure_sub hμ q hd
  rw [hp, hq] at hv
  have hd' := h n _ hn hmg (by rw [hv]; exact le_of_eq (by ring))
  have hL := two_paths_lower hμ h₁ h₂ p.extendNorth q
  have hg : meanPassage μ hu ≤ g μ hu := by
    simpa only [expected, one_smul, Nat.cast_one, div_one] using
      expected_div_le_shape hμ hu (n := 1) one_ne_zero
  have hL' := hL.trans hg
  simp only [layer, north, Prod.fst_zero, Prod.snd_zero, zero_add, sub_zero,
    Int.cast_add, Int.cast_natCast, Int.cast_one] at hL'
  refine le_trans (add_le_add le_rfl ?_) hL'
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hd' (by norm_num)

omit hμ in
private theorem slope_of_sqrt_gain {m p q c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, ((n : ℝ) + 1) * m + c * √(n : ℝ) ≤ p * n + q) :
    m < p := by
  by_contra! hp
  obtain ⟨k, hk⟩ := exists_nat_gt ((q - m) / c)
  rw [div_lt_iff₀ hc] at hk
  have hs := h (k ^ 2)
  rw [Nat.cast_pow, sqrt_sq (Nat.cast_nonneg k)] at hs
  linarith only [hs, hk, mul_le_mul_of_nonneg_right hp (sq_nonneg (k : ℝ))]

/-- Both coefficients are strictly above the one-site mean, even without
assuming that the majorant touches the shape. -/
theorem strict_plane {p q : ℝ}
    (hs : ∀ z : ℝ × ℝ, 0 ≤ z → realShape μ z ≤ p * z.1 + q * z.2) :
    (∫ x, x ∂μ) < p ∧ (∫ x, x ∂μ) < q := by
  obtain ⟨c, hc, h⟩ := shape_near_axis hμ
  have hL (n : ℕ) : ((n : ℝ) + 1) * (∫ x, x ∂μ) + c * √(n : ℝ) ≤
      realShape μ ((n : ℝ), 1) := by
    have he := realShape_lattice hμ ((n : ℤ), 1) (by simp [Prod.le_def])
    simpa only [Int.cast_natCast, Int.cast_one] using (h n).trans_eq he.symm
  constructor
  · refine slope_of_sqrt_gain (q := q) hc fun n ↦ (hL n).trans ?_
    simpa using hs ((n : ℝ), 1) (by simp [Prod.le_def])
  · refine slope_of_sqrt_gain (q := p) hc fun n ↦ (hL n).trans ?_
    rw [realShape_transpose hμ (by simp [Prod.le_def])]
    simpa [add_comm] using hs (1, (n : ℝ)) (by simp [Prod.le_def])

end Shape
end LPP
