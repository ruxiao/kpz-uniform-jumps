module

public import LPP.Shape.Concentration
import Mathlib.Tactic.Linarith

/-!
# Uniform convergence in the closed quadrant, pp. 30 and 35

Proved for a monotone field with convergent integer rays and a continuous,
homogeneous extension of their limits. The finite grid uses spacing
`n / K` in natural numbers, including grid points on both axes.
For last passage, the common event covers every lattice start, and the
normalized maximum converges in mean under condition (B).
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Shape

/-- The displacement divided by the scale, including at scale zero. -/
def scaled (n : ℕ) (u : Site) : ℝ × ℝ := ((u.1 : ℝ) / n, (u.2 : ℝ) / n)

theorem scaled_nonneg (n : ℕ) {u : Site} (hu : 0 ≤ u) : 0 ≤ scaled n u :=
  ⟨div_nonneg (Int.cast_nonneg hu.1) (Nat.cast_nonneg _),
    div_nonneg (Int.cast_nonneg hu.2) (Nat.cast_nonneg _)⟩

theorem scaled_shape {G : ℝ × ℝ → ℝ}
    (hh : ∀ (a : ℝ), 0 ≤ a → ∀ z : ℝ × ℝ, 0 ≤ z → G (a • z) = a * G z)
    (n : ℕ) {u : Site} (hu : 0 ≤ u) :
    G (scaled n u) = G (u.1, u.2) / n := by
  have h : 0 ≤ ((u.1 : ℝ), (u.2 : ℝ)) :=
    ⟨Int.cast_nonneg hu.1, Int.cast_nonneg hu.2⟩
  simpa only [scaled, div_eq_inv_mul, Prod.smul_mk, smul_eq_mul] using
    hh (n : ℝ)⁻¹ (by positivity) _ h

private theorem le_square {n : ℕ} {u : Site} (hu : 0 ≤ u) (hl : layer u = n) :
    u ≤ ((n, n) : Site) := by
  simp only [layer, Prod.le_def, Prod.fst_zero, Prod.snd_zero] at *
  omega

/-- The maximum absolute error, divided by the common length of the displacements. -/
def shellError (F : ∀ u : Site, 0 ≤ u → ℝ) (G : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  ⨆ u : {u : Site // 0 ≤ u ∧ layer u = n}, |(F u.1 u.2.1 - G (u.1.1, u.1.2)) / n|

variable (F : ∀ u : Site, 0 ≤ u → ℝ) (G : ℝ × ℝ → ℝ)

theorem shellError_nonneg (n : ℕ) : 0 ≤ shellError F G n :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem shellError_le {n : ℕ} {b : ℝ}
    (hb : ∀ (u : Site) (hu : 0 ≤ u), layer u = n → |(F u hu - G (u.1, u.2)) / n| ≤ b) :
    shellError F G n ≤ b := by
  have : Nonempty {u : Site // 0 ≤ u ∧ layer u = n} :=
    ⟨⟨(n, 0), by simp [Prod.le_def, layer]⟩⟩
  exact ciSup_le fun u ↦ hb u.1 u.2.1 u.2.2

theorem le_shellError {n : ℕ} {u : Site} (hu : 0 ≤ u) (hl : layer u = n) :
    |(F u hu - G (u.1, u.2)) / n| ≤ shellError F G n := by
  have hfin : {u : Site | 0 ≤ u ∧ layer u = n}.Finite :=
    (Set.finite_Icc 0 ((n, n) : Site)).subset fun _ hu ↦ ⟨hu.1, le_square hu.1 hu.2⟩
  have : Finite {u : Site // 0 ≤ u ∧ layer u = n} := hfin.to_subtype
  let f := fun v : {v : Site // 0 ≤ v ∧ layer v = n} ↦
    |(F v.1 v.2.1 - G (v.1.1, v.1.2)) / n|
  exact le_ciSup (Finite.bddAbove_range f) ⟨u, hu, hl⟩

private theorem grid_scale {n K : ℕ} (hK : 0 < K) (hn : K ≤ n) :
    n ≤ 2 * K * (n / K) := by
  have h₁ := Nat.div_add_mod n K
  have h₂ := Nat.mod_lt n hK
  have h₃ := Nat.le_mul_of_pos_right K (Nat.div_pos hn hK)
  rw [mul_assoc]
  omega

private theorem round_coordinate {n K k : ℕ} (hk : 0 < k) (hs : n ≤ 2 * K * k)
    {x : ℤ} (hx : 0 ≤ x) (hn : x ≤ n) :
    ∃ a b : ℤ, (0 ≤ a ∧ a ≤ 2 * (K : ℤ) + 1) ∧ (0 ≤ b ∧ b ≤ 2 * (K : ℤ) + 1) ∧
      (x - k ≤ k * a ∧ k * a ≤ x) ∧ (x ≤ k * b ∧ k * b ≤ x + k) := by
  have hp : (0 : ℤ) < k := by exact_mod_cast hk
  have hlo := Int.ediv_nonneg hx hp.le
  have hhi := Int.ediv_le_of_le_mul hp
    (hn.trans (show (n : ℤ) ≤ 2 * (K : ℤ) * k by exact_mod_cast hs))
  have hleft := (Int.le_ediv_iff_mul_le hp).mp (le_refl (x / (k : ℤ)))
  have hright := Int.lt_ediv_add_one_mul_self x hp
  refine ⟨x / (k : ℤ), x / (k : ℤ) + 1, ?_⟩
  simp only [add_mul, one_mul, mul_comm (k : ℤ)] at *
  omega

private theorem nearby_coordinate {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {x y : ℤ} (hx : x ≤ n) (hlo : x - k ≤ y) (hhi : y ≤ x + k) :
    (y : ℝ) / n ≤ 2 ∧ dist ((x : ℝ) / n) ((y : ℝ) / n) ≤ (k : ℝ) / n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [div_le_iff₀ hp]
    exact_mod_cast (show y ≤ 2 * (n : ℤ) by omega)
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [abs_le]
    exact_mod_cast (show -(k : ℤ) ≤ x - y ∧ x - y ≤ k by omega)

private theorem nearby {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {u v : Site} (hub : u ≤ ((n, n) : Site)) (hv : 0 ≤ v)
    (hlo : u - ((k, k) : Site) ≤ v) (hhi : v ≤ u + ((k, k) : Site)) :
    scaled n v ∈ Set.Icc (0 : ℝ × ℝ) (2, 2) ∧
      dist (scaled n u) (scaled n v) ≤ (k : ℝ) / n := by
  have h₁ := nearby_coordinate hn hk (x := u.1) (y := v.1) hub.1 hlo.1 hhi.1
  have h₂ := nearby_coordinate hn hk (x := u.2) (y := v.2) hub.2 hlo.2 hhi.2
  rw [Prod.dist_eq]
  exact ⟨⟨scaled_nonneg n hv, h₁.1, h₂.1⟩, max_le h₁.2 h₂.2⟩


private theorem ray_error
    (hh : ∀ (a : ℝ), 0 ≤ a → ∀ z : ℝ × ℝ, 0 ≤ z → G (a • z) = a * G z)
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) {v : Site} (hv : 0 ≤ v) :
    dist (F (k • v) (nsmul_nonneg hv k) / n) (G (scaled n (k • v))) ≤
      dist (F (k • v) (nsmul_nonneg hv k) / k) (G (v.1, v.2)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hkn
  have he : (((k • v).1 : ℝ), ((k • v).2 : ℝ)) =
      (k : ℝ) • ((v.1 : ℝ), (v.2 : ℝ)) := by
    simp [nsmul_eq_mul]
  rw [scaled_shape hh n (nsmul_nonneg hv k), he, hh _ hk'.le _
    ⟨Int.cast_nonneg hv.1, Int.cast_nonneg hv.2⟩, Real.dist_eq, Real.dist_eq, ← sub_div,
    abs_div, abs_of_pos hn']
  refine (div_le_div_of_nonneg_left (abs_nonneg _) hk' (Nat.cast_le.mpr hkn)).trans_eq ?_
  conv_lhs => rhs; rw [← abs_of_pos hk']
  rw [← abs_div, sub_div, mul_div_cancel_left₀ _ hk'.ne']

/-- Proved for arbitrary monotone fields. The error on a whole layer tends
to zero as soon as all the integer ray limits agree with `G`. -/
theorem uniform_of_rays
    (hc : ContinuousOn G (Set.Ici 0))
    (hh : ∀ (a : ℝ), 0 ≤ a → ∀ z : ℝ × ℝ, 0 ≤ z → G (a • z) = a * G z)
    (hmono : ∀ (u v : Site) (hu : 0 ≤ u) (hv : 0 ≤ v), u ≤ v → F u hu ≤ F v hv)
    (hray : ∀ (v : Site) (hv : 0 ≤ v),
      Tendsto (fun k : ℕ ↦ F (k • v) (nsmul_nonneg hv k) / k) atTop (𝓝 (G (v.1, v.2)))) :
    Tendsto (shellError F G) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  have hc' : UniformContinuousOn G (Set.Icc (0 : ℝ × ℝ) (2, 2)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hc.mono fun _ h ↦ h.1)
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp hc' (ε / 4) (by positivity)
  obtain ⟨d, hd'⟩ := exists_nat_one_div_lt hd
  let K := d + 1
  have hK : 0 < K := Nat.succ_pos _
  have hKd : 1 / (K : ℝ) < δ := by simpa only [K, Nat.cast_add, Nat.cast_one] using hd'
  let B : Site := (2 * (K : ℤ) + 1, 2 * (K : ℤ) + 1)
  have hgrid : ∀ᶠ k : ℕ in atTop, ∀ v ∈ Set.Icc 0 B, ∀ hv : 0 ≤ v,
      dist (F (k • v) (nsmul_nonneg hv k) / k) (G (v.1, v.2)) < ε / 4 := by
    refine (Set.finite_Icc 0 B).eventually_all.mpr fun v hv ↦ ?_
    exact (Metric.tendsto_nhds.mp (hray v hv.1) _ (by positivity : 0 < ε / 4)).mono
      fun _ h _ ↦ h
  filter_upwards [eventually_ge_atTop K,
    (Nat.tendsto_div_const_atTop hK.ne').eventually hgrid] with n hn hg
  let k := n / K
  have hn' := hK.trans_le hn
  have hk : 0 < k := Nat.div_pos hn hK
  have hkn : k ≤ n := Nat.div_le_self n K
  have hs : n ≤ 2 * K * k := grid_scale hK hn
  have hsmall : (k : ℝ) / n < δ := by
    refine lt_of_le_of_lt ?_ hKd
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn') (Nat.cast_pos.mpr hK), one_mul]
    exact_mod_cast Nat.div_mul_le_self n K
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (shellError_nonneg F G n)]
  refine lt_of_le_of_lt (shellError_le F G (b := ε / 2) ?_) (by linarith)
  intro u hu hl
  have hub := le_square hu hl
  have hm : scaled n u ∈ Set.Icc (0 : ℝ × ℝ) (2, 2) :=
    (nearby hn' hkn hub hu (sub_le_self _ ⟨by simp, by simp⟩)
      (le_add_of_nonneg_right ⟨by simp, by simp⟩)).1
  have hclose (v : Site) (hv : v ∈ Set.Icc 0 B)
      (hlo : u - ((k, k) : Site) ≤ k • v) (hhi : k • v ≤ u + ((k, k) : Site)) :
      |F (k • v) (nsmul_nonneg hv.1 k) / n - G (scaled n u)| ≤ ε / 2 := by
    have hv' := nsmul_nonneg hv.1 k
    obtain ⟨hm', hdv⟩ := nearby hn' hkn hub hv' hlo hhi
    have h₁ := (ray_error F G hh hk hkn hv.1).trans_lt (hg v hv hv.1)
    have h₂ := hδ _ hm _ hm' (hdv.trans_lt hsmall)
    rw [← Real.dist_eq]
    refine (dist_triangle_right _ _ (G (scaled n (k • v)))).trans ?_
    linarith only [h₁, h₂]
  obtain ⟨a, b, ha, hb, h₁, h₂⟩ := round_coordinate hk hs (x := u.1) hu.1 hub.1
  obtain ⟨c, d, hc, hd, h₃, h₄⟩ := round_coordinate hk hs (x := u.2) hu.2 hub.2
  have hlb : k • ((a, c) : Site) ≤ u := ⟨h₁.2, h₃.2⟩
  have hrb : u ≤ k • ((b, d) : Site) := ⟨h₂.1, h₄.1⟩
  have hstep : 0 ≤ ((k, k) : Site) := ⟨by simp, by simp⟩
  have hl' := hclose (a, c) ⟨⟨ha.1, hc.1⟩, ha.2, hc.2⟩ ⟨h₁.1, h₃.1⟩
    (hlb.trans (le_add_of_nonneg_right hstep))
  have hr' := hclose (b, d) ⟨⟨hb.1, hd.1⟩, hb.2, hd.2⟩
    ((sub_le_self _ hstep).trans hrb) ⟨h₂.2, h₄.2⟩
  rw [sub_div, ← scaled_shape hh n hu, abs_le]
  exact ⟨(abs_le.mp hl').1.trans (sub_le_sub_right
    (div_le_div_of_nonneg_right
      (hmono _ _ (nsmul_nonneg (show 0 ≤ ((a, c) : Site) from ⟨ha.1, hc.1⟩) k) hu hlb) (Nat.cast_nonneg n)) _),
    (sub_le_sub_right
      (div_le_div_of_nonneg_right
        (hmono _ _ hu (nsmul_nonneg (show 0 ≤ ((b, d) : Site) from ⟨hb.1, hd.1⟩) k) hrb) (Nat.cast_nonneg n)) _).trans
          (abs_le.mp hr').2⟩


/-- Proved for every convergent sequence of directions from the layers
`m j`, with `m j → ∞`. The sequence may be chosen after the field is fixed. -/
theorem tendsto_of_uniform
    (hc : ContinuousOn G (Set.Ici 0))
    (hh : ∀ (a : ℝ), 0 ≤ a → ∀ z : ℝ × ℝ, 0 ≤ z → G (a • z) = a * G z)
    (he : Tendsto (shellError F G) atTop (𝓝 0))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {v : ℕ → Site} (hv : ∀ j, 0 ≤ v j)
    (hl : ∀ j, layer (v j) = m j) {z : ℝ × ℝ}
    (hz : Tendsto (fun j ↦ scaled (m j) (v j)) atTop (𝓝 z)) :
    Tendsto (fun j ↦ F (v j) (hv j) / m j) atTop (𝓝 (G z)) := by
  have hmem : ∀ᶠ j in atTop, scaled (m j) (v j) ∈ Set.Ici 0 :=
    Eventually.of_forall fun j ↦ scaled_nonneg _ (hv j)
  have hz' := isClosed_Ici.mem_of_tendsto hz hmem
  have ht := (hc z hz').tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ hz hmem)
  have hdiff : Tendsto (fun j ↦ (F (v j) (hv j) - G ((v j).1, (v j).2)) / m j)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(he.comp hm).eventually (gt_mem_nhds hε)] with j hj
    rw [Real.dist_eq, sub_zero]
    exact (le_shellError F G (hv j) (hl j)).trans_lt hj
  simpa only [Function.comp_def, zero_add, sub_div, scaled_shape hh _ (hv _),
    sub_add_cancel] using hdiff.add ht

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Proved on one event for every starting site, including the axis endpoints. -/
theorem ae_uniform (hμ : ConditionB μ) (G : ℝ × ℝ → ℝ)
    (hc : ContinuousOn G (Set.Ici 0))
    (hh : ∀ (a : ℝ), 0 ≤ a → ∀ z : ℝ × ℝ, 0 ≤ z → G (a • z) = a * G z)
    (hagree : ∀ (u : Site) (hu : 0 ≤ u), G (u.1, u.2) = g μ hu) :
    ∀ᵐ ω ∂iid μ, ∀ x, Tendsto (shellError (fun _ hu ↦ score ω x hu) G) atTop (𝓝 0) := by
  filter_upwards [rayLimits_of_conditionB hμ, hμ.ae_weights] with ω hr hw
  intro x
  refine uniform_of_rays _ _ hc hh (fun _ _ hu hv ↦ score_mono hw x hu hv) ?_
  intro u hu
  rw [hagree u hu]
  exact hr x u hu

theorem measurable_shellError (x : Site) (n : ℕ) :
    Measurable (fun ω ↦ shellError (fun _ hu ↦ score ω x hu) G n) := by
  unfold shellError score
  exact Measurable.iSup fun _ ↦
    continuous_abs.measurable.comp (((measurable_passage _).sub measurable_const).div_const _)

theorem shellError_le_one (hμ : ConditionB μ) (G : ℝ × ℝ → ℝ)
    (hagree : ∀ (u : Site) (hu : 0 ≤ u), G (u.1, u.2) = g μ hu)
    {ω : Site → ℝ} (hw : ∀ y, ω y ∈ Set.Icc (0 : ℝ) 1) (x : Site) (n : ℕ) :
    shellError (fun _ hu ↦ score ω x hu) G n ≤ 1 := by
  refine shellError_le _ _ fun u hu hl ↦ ?_
  have hg := shape_mem_Icc hμ hu
  have hp : score ω x hu ∈ Set.Icc (0 : ℝ) (layer u) := by
    have he : layer (x + u) - layer x = layer u := by simp [layer]; ring
    unfold score
    rw [← he]
    exact passage_mem_Icc hw _
  rw [hagree _ hu, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), one_mul, abs_le]
  rw [hl, Int.cast_natCast] at hp hg
  constructor <;> linarith only [hp.1, hp.2, hg.1, hg.2]

/-- Proved in mean for each start. The maximum over directions is taken
inside the expectation. -/
theorem mean_uniform (hμ : ConditionB μ) (G : ℝ × ℝ → ℝ)
    (hc : ContinuousOn G (Set.Ici 0))
    (hh : ∀ (a : ℝ), 0 ≤ a → ∀ z : ℝ × ℝ, 0 ≤ z → G (a • z) = a * G z)
    (hagree : ∀ (u : Site) (hu : 0 ≤ u), G (u.1, u.2) = g μ hu) (x : Site) :
    Tendsto (fun n ↦ ∫ ω, shellError (fun _ hu ↦ score ω x hu) G n ∂iid μ)
      atTop (𝓝 0) := by
  have hb (n : ℕ) : ∀ᵐ ω ∂iid μ, ‖shellError (fun _ hu ↦ score ω x hu) G n‖ ≤ 1 := by
    filter_upwards [hμ.ae_weights] with ω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (shellError_nonneg _ _ _)]
    exact shellError_le_one hμ G hagree hw x n
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := fun n ω ↦ shellError (fun _ hu ↦ score ω x hu) G n) (f := fun _ ↦ (0 : ℝ))
    (fun _ ↦ 1) (fun n ↦ (measurable_shellError G x n).aestronglyMeasurable)
    (integrable_const _) hb ((ae_uniform hμ G hc hh hagree).mono fun _ h ↦ h x)

end LPP.Shape

