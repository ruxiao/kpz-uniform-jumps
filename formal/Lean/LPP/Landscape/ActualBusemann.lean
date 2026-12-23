module

public import LPP.Landscape.ActualShape
public import LPP.Variance.Rate
public import Mathlib.Probability.Moments.Variance

/-!
# Directional limits and their variance rate in Theorem 1.1

These definitions specify (1.1) and the variance rate on p. 3. Existence
of the limits is an internal hypothesis. Proved here are eventual
reachability, uniqueness of the directional limits and the variance
rate, and the conditional reduction to the variance recurrence.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace LPP.Landscape
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v D D' : ℝ}

def lengthOne (z : Site) : ℝ := |(z.1 : ℝ)| + |(z.2 : ℝ)|

def InDirection (v : ℝ) (z : ℕ → Site) : Prop :=
  Tendsto (fun n ↦ lengthOne (z n)) atTop atTop ∧
  Tendsto (fun n ↦ (((z n).1 : ℝ) / lengthOne (z n), ((z n).2 : ℝ) / lengthOne (z n)))
    atTop (𝓝 (v, 1 - v))

theorem InDirection.eventually_le {z : ℕ → Site} (h : InDirection v z)
    (hv : v ∈ Ioo (0:ℝ) 1) (x : Site) : ∀ᶠ n in atTop, x ≤ z n := by
  have hx := Tendsto.pos_mul_atTop hv.1 ((continuous_fst.tendsto _).comp h.2) h.1
  have hy := Tendsto.pos_mul_atTop (sub_pos.mpr hv.2) ((continuous_snd.tendsto _).comp h.2) h.1
  filter_upwards [hx.eventually (eventually_ge_atTop (x.1 : ℝ)),
    hy.eventually (eventually_ge_atTop (x.2 : ℝ)),
    h.1.eventually (eventually_gt_atTop 0)] with n h₁ h₂ hn
  simp only [Function.comp_apply, div_mul_cancel₀ _ hn.ne'] at h₁ h₂
  exact ⟨Int.cast_le.mp h₁, Int.cast_le.mp h₂⟩

theorem direction_exists (hv : v ∈ Ioo (0:ℝ) 1) : ∃ z, InDirection v z := by
  let z (n : ℕ) := latticeFloor ((n:ℝ) • ((v, 1-v) : ℝ × ℝ))
  have hx : Tendsto (fun n ↦ ((z n).1 : ℝ) / n) atTop (𝓝 v) := by
    simpa [z, latticeFloor] using floor_ratio hv.1.le
  have hy : Tendsto (fun n ↦ ((z n).2 : ℝ) / n) atTop (𝓝 (1-v)) := by
    simpa [z, latticeFloor] using floor_ratio (sub_nonneg.mpr hv.2.le)
  have hl : Tendsto (fun n ↦ lengthOne (z n) / n) atTop (𝓝 1) := by
    simpa [lengthOne, z, latticeFloor, add_div] using hx.add hy
  refine ⟨z, ?_, ?_⟩
  · refine (Tendsto.pos_mul_atTop zero_lt_one hl
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  · have ht := (hx.div hl one_ne_zero).prodMk_nhds (hy.div hl one_ne_zero)
    simp only [div_one] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact Prod.ext (div_div_div_cancel_right₀ hn' _ _) (div_div_div_cancel_right₀ hn' _ _)

/-- The arbitrary value outside reachability affects only finitely many
terms along an interior direction. -/
def passageTo (ω : Site → ℝ) (x z : Site) : ℝ :=
  if h : x ≤ z then passage ω h else 0

abbrev BusemannField := (Site → ℝ) → Site → Site → ℝ

/-- The full-measure event can depend on the direction, and is simultaneous
in the two starting sites and all sequences of terminals. -/
def BusemannLimit (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) (B : BusemannField) : Prop :=
  ∀ᵐ ω ∂iid μ, ∀ (x y : Site) (z : ℕ → Site), InDirection v z →
    Tendsto (fun n ↦ passageTo ω x (z n) - passageTo ω y (z n)) atTop (𝓝 (B ω x y))

def horizontalVariance (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : BusemannField) (m : ℕ) : ℝ :=
  variance (fun ω ↦ B ω 0 (m, -(m : ℤ))) (iid μ)

structure DirectionalRate (μ : Measure ℝ) [IsProbabilityMeasure μ] (v D : ℝ) : Prop where
  lower : deriv (simplex μ) v ^ 2 < D
  exists_field : ∃ B : BusemannField, BusemannLimit μ v B ∧
    (∀ m : ℕ, MemLp (fun ω ↦ B ω 0 (m, -(m : ℤ))) 2 (iid μ)) ∧
    Tendsto (fun m ↦ horizontalVariance μ B m / m) atTop (𝓝 D)

variable {B B' : BusemannField}

theorem BusemannLimit.unique (h : BusemannLimit μ v B) (h' : BusemannLimit μ v B')
    (hv : v ∈ Ioo (0:ℝ) 1) : B =ᵐ[iid μ] B' := by
  obtain ⟨z, hz⟩ := direction_exists hv
  filter_upwards [h, h'] with ω hω hω'
  exact funext fun x ↦ funext fun y ↦ tendsto_nhds_unique (hω x y z hz) (hω' x y z hz)

theorem BusemannLimit.horizontalVariance_zero (h : BusemannLimit μ v B)
    (hv : v ∈ Ioo (0:ℝ) 1) : horizontalVariance μ B 0 = 0 := by
  obtain ⟨z, hz⟩ := direction_exists hv
  refine (variance_congr (Y := 0) ?_).trans (variance_zero _)
  filter_upwards [h] with ω hω
  have he := hω 0 0 z hz
  simp only [sub_self] at he
  simpa [show ((0,0) : Site) = 0 from rfl] using tendsto_nhds_unique he (tendsto_const_nhds (x := (0:ℝ)))

theorem DirectionalRate.pos (h : DirectionalRate μ v D) : 0 < D :=
  (sq_nonneg _).trans_lt h.lower

theorem DirectionalRate.unique (h : DirectionalRate μ v D) (h' : DirectionalRate μ v D')
    (hv : v ∈ Ioo (0:ℝ) 1) : D = D' := by
  obtain ⟨B, hb, -, ht⟩ := h.exists_field
  obtain ⟨B', hb', -, ht'⟩ := h'.exists_field
  refine tendsto_nhds_unique ht (ht'.congr fun m ↦ ?_)
  exact congrArg (· / (m:ℝ)) (variance_congr ((hb'.unique hb hv).mono
    fun ω hω ↦ congrFun (congrFun hω 0) (m, -(m : ℤ))))

theorem directionalRate_of_recurrence (hv : v ∈ Ioo (0:ℝ) 1) (h : BusemannLimit μ v B)
    (hi : ∀ m : ℕ, MemLp (fun ω ↦ B ω 0 (m, -(m : ℤ))) 2 (iid μ))
    {q : ℕ → ℝ} {δ c C ρ : ℝ} (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ)
    (hstep : ∀ k : ℕ, 1 ≤ k → horizontalVariance μ B k - horizontalVariance μ B (k - 1) =
      deriv (simplex μ) v ^ 2 + 2 * q k)
    (hlower : ∀ k : ℕ, 1 ≤ k → c / Real.log (2 + (k : ℝ)) ^ 18 ≤ q k)
    (herror : ∀ k : ℕ, 1 ≤ k → |q k - δ| ≤ C * (k : ℝ) ^ (-ρ)) :
    DirectionalRate μ v (deriv (simplex μ) v ^ 2 + 2 * δ) := by
  obtain ⟨-, hD, ht, -⟩ := Variance.variance_rate hc hC hρ
    (h.horizontalVariance_zero hv) hstep hlower herror
  exact ⟨hD, B, h, hi, ht⟩

end LPP.Landscape
