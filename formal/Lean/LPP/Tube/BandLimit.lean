module

public import LPP.Shape.Limit
public import LPP.LowerTail.Scales
import Mathlib.Tactic.Linarith

/-!
# Mean cost at a prescribed scaled endpoint, p. 47

First pass from the uniform shape limit in mean to mean passage along
an arbitrary convergent sequence of directions. The endpoint cost includes
the terminal weight on the last row of the slab. Its contribution to the
normalized expectation tends to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem meanPassage_shell_bound (hμ : ConditionB μ) {v : Site} (hv : 0 ≤ v)
    {n : ℕ} (hl : layer v = n) :
    |(meanPassage μ hv - realShape μ (v.1, v.2)) / n| ≤
      ∫ ω, shellError (fun _ hu => score ω 0 hu) (realShape μ) n ∂iid μ := by
  have hi : Integrable (fun ω => shellError (fun _ hu => score ω 0 hu) (realShape μ) n)
      (iid μ) := by
    refine Integrable.of_bound (measurable_shellError _ _ _).aestronglyMeasurable 1 ?_
    filter_upwards [hμ.ae_weights] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (shellError_nonneg _ _ _)]
    exact shellError_le_one hμ _ (realShape_lattice hμ) hw _ _
  have he : (∫ ω, (passage ω hv - realShape μ (v.1, v.2)) / n ∂iid μ) =
      (meanPassage μ hv - realShape μ (v.1, v.2)) / n := by
    rw [integral_div, integral_sub (hμ.integrable_passage hv) (integrable_const _),
      integral_const, probReal_univ, one_smul, meanPassage]
  rw [← he, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  simpa only [score, zero_add] using
    le_shellError (fun _ hu => score ω 0 hu) (realShape μ) hv hl

/-- Passage in mean at a moving endpoint. The normalizing scale can be
different from the number of steps. -/
theorem meanPassage_scaled_tendsto (hμ : ConditionB μ) {l : ℕ → ℕ}
    (hl : Tendsto l atTop atTop) {v : ℕ → Site} (hv : ∀ k, 0 ≤ v k)
    {z : ℝ × ℝ} (hz : 0 < z.1 + z.2)
    (ht : Tendsto (fun k => scaled (l k) (v k)) atTop (𝓝 z)) :
    Tendsto (fun k => meanPassage μ (hv k) / l k) atTop (𝓝 (realShape μ z)) := by
  let n (k : ℕ) := (layer (v k)).toNat
  have hn (k : ℕ) : layer (v k) = n k :=
    (Int.toNat_of_nonneg (by simpa [layer] using layer_mono (hv k))).symm
  have hs : Tendsto (fun k => (n k : ℝ) / l k) atTop (𝓝 (z.1 + z.2)) := by
    refine (ht.fst_nhds.add ht.snd_nhds).congr fun k => ?_
    simp only [scaled, ← add_div, ← Int.cast_add]
    rw [← show layer (v k) = (v k).1 + (v k).2 from rfl, hn, Int.cast_natCast]
  have hnt : Tendsto n atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp
      ((hs.pos_mul_atTop hz (tendsto_natCast_atTop_atTop.comp hl)).congr' ?_)
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with k hk
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')
  have hdiff : Tendsto
      (fun k => (meanPassage μ (hv k) - realShape μ ((v k).1, (v k).2)) / n k)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [((mean_uniform_shape hμ 0).comp hnt).eventually (gt_mem_nhds hε)]
      with k hk
    rw [Real.dist_eq, sub_zero]
    exact (meanPassage_shell_bound hμ (hv k) (hn k)).trans_lt hk
  have hmem : ∀ᶠ k in atTop, scaled (l k) (v k) ∈ Ici 0 :=
    .of_forall fun k => scaled_nonneg _ (hv k)
  have hz' := isClosed_Ici.mem_of_tendsto ht hmem
  have hg := ((continuousOn_realShape hμ) z hz').tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht hmem)
  have h := (hdiff.mul hs).add hg
  rw [zero_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [hnt.eventually (eventually_gt_atTop 0)] with k hk
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'),
    scaled_shape (realShape_smul hμ) _ (hv k), sub_div, sub_add_cancel]

end LPP.Shape

namespace LPP.Tube
open Shape LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {x : ℝ}

/-- Exact accounting for the last vertex, before taking the shape limit. -/
theorem endpointCost_eq_meanPassage (hμ : ConditionB μ) (p : ℝ) (hm : 0 < m) (j : ℕ) :
    endpointCost μ p hm j = p * j + price μ p * m -
      meanPassage μ (show (0 : Site) ≤ ((j : ℤ), m - 1) from
        ⟨Int.natCast_nonneg _, by change 0 ≤ m - 1; omega⟩) - ∫ r, r ∂μ := by
  have hv : (0 : Site) ≤ ((j : ℤ), m - 1) := ⟨Int.natCast_nonneg _, by change 0 ≤ m - 1; omega⟩
  have he (ω : Site → ℝ) : endpointValue ω p (price μ p) hm (Int.natCast_nonneg j) =
      passage ω hv + ω ((j : ℤ), m - 1) - p * j - price μ p * m := by
    simp [endpointValue, rowValue]
  have hi := hμ.integrable_passage hv
  have hw := hμ.integrable_weight ((j : ℤ), m - 1)
  have hi' : Integrable (fun ω => passage ω hv + ω ((j : ℤ), m - 1)) (iid μ) := hi.add hw
  have hi'' : Integrable (fun ω => passage ω hv + ω ((j : ℤ), m - 1) - p * j) (iid μ) :=
    hi'.sub (integrable_const _)
  unfold endpointCost cost meanPassage
  simp_rw [he]
  rw [integral_sub hi'' (integrable_const _),
    integral_sub hi' (integrable_const _), integral_add hi hw, iid_mean_weight]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- Any sequence of columns with the required macroscopic limit gives
the same normalized cost. Starting at index one keeps the height positive. -/
theorem endpointCost_tendsto (hμ : ConditionB μ) (p : ℝ) (hm : 0 < m) (hx : 0 ≤ x)
    {j : ℕ → ℕ}
    (hj : Tendsto (fun k => (j k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (m * x))) :
    Tendsto (fun k : ℕ => endpointCost μ p
      (mul_pos (Int.natCast_pos.mpr (Nat.succ_pos k)) hm) (j k) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (m * deficit μ p x)) := by
  let l (k : ℕ) := k + 1
  let v (k : ℕ) : Site := (j k, (l k : ℤ) * m - 1)
  have hl : Tendsto l atTop atTop := tendsto_add_atTop_nat 1
  have hl' : Tendsto (fun k => (l k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hl
  have hlk (k) : (l k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hv (k) : 0 ≤ v k := by
    have h : 0 < ((k + 1 : ℕ) : ℤ) * m := mul_pos (Int.natCast_pos.mpr (Nat.succ_pos k)) hm
    exact ⟨Int.natCast_nonneg _, by change 0 ≤ ((k + 1 : ℕ) : ℤ) * m - 1; omega⟩
  have hm' : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  have hr : Tendsto (fun k => (((l k : ℤ) * m - 1 : ℤ) : ℝ) / l k)
      atTop (𝓝 (m : ℝ)) := by
    have ht : Tendsto (fun k => (m : ℝ) - 1 / (l k : ℝ)) atTop (𝓝 ((m : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hl')
    rw [sub_zero] at ht
    refine ht.congr fun k => ?_
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, sub_div,
      mul_div_cancel_left₀ _ (hlk k)]
  have hvz : Tendsto (fun k => scaled (l k) (v k)) atTop (𝓝 ((m : ℝ) * x, (m : ℝ))) := by
    simpa only [scaled, v, Int.cast_natCast, l] using hj.prodMk_nhds hr
  have hlm := meanPassage_scaled_tendsto hμ hl hv
    (show 0 < (m : ℝ) * x + m by positivity) hvz
  have hg : realShape μ ((m : ℝ) * x, (m : ℝ)) = m * crossSection μ x := by
    simpa [crossSection, Prod.smul_mk] using
      realShape_smul hμ m hm'.le (x, 1) ⟨hx, zero_le_one⟩
  rw [hg] at hlm
  have ht := (((hj.const_mul p).add_const (price μ p * m)).sub hlm).sub
    ((tendsto_const_nhds (x := ∫ r, r ∂μ)).div_atTop hl')
  rw [show p * ((m : ℝ) * x) + price μ p * m - m * crossSection μ x - 0 =
    m * deficit μ p x by unfold deficit; ring] at ht
  refine ht.congr fun k => ?_
  rw [endpointCost_eq_meanPassage hμ, Int.cast_mul, Int.cast_natCast,
    sub_div, sub_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_cancel_left₀ _ (hlk k)]

theorem endpointCost_floor_tendsto (hμ : ConditionB μ) (p : ℝ) (hm : 0 < m) (hx : 0 ≤ x) :
    Tendsto (fun k : ℕ => endpointCost μ p
      (mul_pos (Int.natCast_pos.mpr (Nat.succ_pos k)) hm)
      ⌊((k + 1 : ℕ) : ℝ) * m * x⌋₊ / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (m * deficit μ p x)) := by
  refine endpointCost_tendsto hμ p hm hx ?_
  simpa only [Function.comp_def, mul_assoc] using
    (floor_ratio (mul_nonneg (Int.cast_nonneg (R := ℝ) hm.le) hx)).comp
      (tendsto_add_atTop_nat 1)

/-- Passing to the shape limit in the finite-slab displacement bound gives
(3.16) with exactly the same constant. -/
theorem band_bound_of_finite (hμ : ConditionB μ) {p C A : ℝ} {hm : 0 < m}
    (hbound : ∀ (k : ℕ) (hk : 0 < k) (j : ℕ),
      |(j : ℝ) - k * (firstMin μ p hm : ℝ)| ≤
        C * widthAt μ p hm A *
          (k + endpointCost μ p (mul_pos (Int.natCast_pos.mpr hk) hm) j / A))
    (x : ℝ) (hx : 0 ≤ x) :
    |(m : ℝ) * x - firstMin μ p hm| ≤
      C * widthAt μ p hm A * (1 + m * deficit μ p x / A) := by
  let j (k : ℕ) := ⌊((k + 1 : ℕ) : ℝ) * m * x⌋₊
  have hj : Tendsto (fun k : ℕ => (j k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (m * x)) := by
    simpa only [Function.comp_def, j, mul_assoc] using
      (floor_ratio (mul_nonneg (Int.cast_nonneg (R := ℝ) hm.le) hx)).comp
        (tendsto_add_atTop_nat 1)
  have hl := (hj.sub_const (firstMin μ p hm : ℝ)).abs
  have hr := (((endpointCost_tendsto hμ p hm hx hj).div_const A).const_add 1).const_mul
    (C * widthAt μ p hm A)
  refine le_of_tendsto_of_tendsto' hl hr fun k => ?_
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hb := div_le_div_of_nonneg_right (hbound (k + 1) (Nat.succ_pos k) (j k)) hk.le
  rw [show ∀ r : ℝ, |r| / ((k + 1 : ℕ) : ℝ) = |r / ((k + 1 : ℕ) : ℝ)| by
    intro r; rw [abs_div, abs_of_pos hk], sub_div, mul_div_cancel_left₀ _ hk.ne',
    mul_div_assoc, add_div, div_self hk.ne', div_right_comm] at hb
  exact hb

end LPP.Tube
