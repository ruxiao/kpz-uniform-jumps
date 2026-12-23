module

public import LPP.Shape.Extension
import Mathlib.Tactic.Linarith

/-! # Boundary values and continuity of the homogeneous extension, pp. 29–30 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Shape
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {z : ℝ × ℝ} {m : ℝ} {H : ℝ → ℝ}

/-- Bounds at integer points pass to the extension along the same approximating sequence. -/
theorem realShape_bounds (hμ : ConditionB μ)
    (hlo : ∀ (u : Site) (hu : 0 ≤ u), (layer u : ℝ) * m ≤ g μ hu)
    (hc : ContinuousOn H (Icc 0 1))
    (hup : ∀ (u : Site) (hu : 0 ≤ u), 0 < layer u →
      g μ hu / (layer u : ℝ) ≤ m + H ((u.1 : ℝ) / (layer u : ℝ)))
    (hz : 0 ≤ z) (hp : 0 < z.1 + z.2) :
    (z.1 + z.2) * m ≤ realShape μ z ∧
      realShape μ z ≤ (z.1 + z.2) * (m + H (z.1 / (z.1 + z.2))) := by
  let u (n : ℕ) := latticeFloor ((n : ℝ) • z)
  have hu (n) : 0 ≤ u n := latticeFloor_nonneg _
  have hx : Tendsto (fun n => ((u n).1 : ℝ) / n) atTop (𝓝 z.1) := by
    simpa [u, latticeFloor] using floor_ratio hz.1
  have hy : Tendsto (fun n => ((u n).2 : ℝ) / n) atTop (𝓝 z.2) := by
    simpa [u, latticeFloor] using floor_ratio hz.2
  have hl : Tendsto (fun n => (layer (u n) : ℝ) / n) atTop (𝓝 (z.1 + z.2)) := by
    simpa [layer, add_div] using hx.add hy
  have hp' : ∀ᶠ n : ℕ in atTop, 0 < (layer (u n) : ℝ) := by
    filter_upwards [hl.eventually_const_lt hp] with n hn
    exact lt_of_not_ge fun hn' => hn.not_ge (div_nonpos_of_nonpos_of_nonneg hn' (Nat.cast_nonneg n))
  have hratio : Tendsto (fun n => ((u n).1 : ℝ) / (layer (u n) : ℝ))
      atTop (𝓝[Icc (0 : ℝ) 1] (z.1 / (z.1 + z.2))) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · refine (hx.div hl hp.ne').congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
      exact div_div_div_cancel_right₀ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn) _ _
    · filter_upwards [hp'] with n hn
      exact ⟨div_nonneg (Int.cast_nonneg (hu n).1) hn.le,
        (div_le_one hn).mpr (Int.cast_le.mpr (le_add_of_nonneg_right (hu n).2))⟩

  have hH := (hc _ (show z.1 / (z.1 + z.2) ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg hz.1 hp.le, (div_le_one hp).mpr (le_add_of_nonneg_right hz.2)⟩)).tendsto.comp hratio
  have hg : Tendsto (fun n => g μ (hu n) / n) atTop (𝓝 (realShape μ z)) :=
    realShape_tendsto hμ hz
  constructor
  · refine le_of_tendsto_of_tendsto' (hl.mul_const m) hg fun n => ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hlo _ _) (Nat.cast_nonneg _)
  · refine le_of_tendsto_of_tendsto hg (hl.mul (tendsto_const_nhds.add hH)) ?_
    filter_upwards [hp'] with n hn
    rw [div_mul_eq_mul_div, mul_comm (layer (u n) : ℝ)]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hn).mp
      (hup _ _ (by exact_mod_cast hn))) (Nat.cast_nonneg _)

theorem continuousOn_of_bounds (hμ : ConditionB μ)
    (hlo : ∀ (u : Site) (hu : 0 ≤ u), (layer u : ℝ) * m ≤ g μ hu)
    (hc : ContinuousOn H (Icc 0 1)) (h0 : H 0 = 0) (h1 : H 1 = 0)
    (hup : ∀ (u : Site) (hu : 0 ≤ u), 0 < layer u →
      g μ hu / (layer u : ℝ) ≤ m + H ((u.1 : ℝ) / (layer u : ℝ))) :
    ContinuousOn (realShape μ) (Ici 0) := by
  intro z hz
  change 0 ≤ z at hz
  have hs : Continuous (fun z : ℝ × ℝ => z.1 + z.2) := continuous_fst.add continuous_snd
  have hsum := hs.continuousWithinAt (x := z) (s := Ici 0)
  have hl : 0 ≤ z.1 := hz.1
  have hr : 0 ≤ z.2 := hz.2
  by_cases hi : 0 < z.1 ∧ 0 < z.2
  · have hm : z ∈ interior (Ici (0 : ℝ × ℝ)) := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hi.1),
        continuous_snd.continuousAt.eventually (Ioi_mem_nhds hi.2)] with w h₁ h₂
      exact ⟨le_of_lt h₁, le_of_lt h₂⟩
    exact ((realShape_concave hμ).continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hm)).continuousWithinAt
  rcases (add_nonneg hl hr).eq_or_lt with hzero | hp
  · have he : z = 0 := Prod.ext (by change z.1 = 0; linarith) (by change z.2 = 0; linarith)
    change Tendsto (realShape μ) (𝓝[Ici 0] z) (𝓝 (realShape μ z))
    rw [show realShape μ z = 0 by rw [he, realShape_zero hμ]]

    have hs0 : Tendsto (fun w : ℝ × ℝ => w.1 + w.2) (𝓝[Ici 0] z) (𝓝 0) := by
      simpa only [← hzero] using hsum.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw using (realShape_mem hμ hw).1
    · filter_upwards [self_mem_nhdsWithin] with w hw using (realShape_mem hμ hw).2
  have hb {w : ℝ × ℝ} := realShape_bounds (z := w) hμ hlo hc hup
  have hv : H (z.1 / (z.1 + z.2)) = 0 := by
    rcases hl.eq_or_lt with he | he
    · simp [← he, h0]
    have h : z.2 = 0 := le_antisymm (le_of_not_gt (fun h => hi ⟨he, h⟩)) hr
    simp [h, he.ne', h1]
  have he : realShape μ z = (z.1 + z.2) * m := by
    refine le_antisymm ?_ (hb hz hp).1
    simpa only [hv, add_zero] using (hb hz hp).2
  have hpos : ∀ᶠ w : ℝ × ℝ in 𝓝[Ici 0] z, 0 < w.1 + w.2 :=
    hsum.tendsto.eventually_const_lt hp
  have ht : Tendsto (fun w : ℝ × ℝ => w.1 / (w.1 + w.2))
      (𝓝[Ici 0] z) (𝓝[Icc 0 1] (z.1 / (z.1 + z.2))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt.tendsto.div
      hsum.tendsto hp.ne', ?_⟩
    filter_upwards [hpos, self_mem_nhdsWithin] with w hw hw'
    change 0 ≤ w at hw'
    exact ⟨div_nonneg hw'.1 hw.le, (div_le_one hw).mpr (le_add_of_nonneg_right hw'.2)⟩
  have hfin := (hc _ (show z.1 / (z.1 + z.2) ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg hl hp.le, (div_le_one hp).mpr (le_add_of_nonneg_right hr)⟩)).tendsto.comp ht
  have hh := hsum.tendsto.mul ((tendsto_const_nhds (x := m)).add hfin)
  rw [hv, add_zero] at hh
  unfold ContinuousWithinAt
  rw [he]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hsum.tendsto.mul_const m) hh ?_ ?_
  · filter_upwards [hpos, self_mem_nhdsWithin] with w hw hw' using (hb hw' hw).1
  · filter_upwards [hpos, self_mem_nhdsWithin] with w hw hw' using (hb hw' hw).2

end LPP.Shape
