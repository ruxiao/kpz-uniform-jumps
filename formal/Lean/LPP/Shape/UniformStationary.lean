module

public import LPP.Shape.Uniform
public import LPP.Shape.Extension
public import LPP.Stationary.Shape
import Mathlib.Tactic.Linarith

/-!
# Stationary increments on all directions, p. 35

Proved for an integrable stationary recovering law with weight marginal
the product law under condition (B). The random plane dominates the real
shape. Given continuity of the shape, equality holds at every accumulation
direction of every recovering path on one full-measure event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {π : ProbabilityMeasure Environment} {ν : ProbabilityMeasure State}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : State} {γ : ℕ → Site}

/-- The plane determined by the two random slopes on the axes. -/
def plane (ν : ProbabilityMeasure State) (s : State) (z : ℝ × ℝ) : ℝ :=
  z.1 * slope ν (1, 0) s + z.2 * slope ν (0, 1) s

theorem continuous_plane (ν : ProbabilityMeasure State) (s : State) :
    Continuous (plane ν s) := by
  unfold plane
  fun_prop

theorem plane_smul (ν : ProbabilityMeasure State) (s : State)
    (a : ℝ) (_ : 0 ≤ a) (z : ℝ × ℝ) (_ : 0 ≤ z) :
    plane ν s (a • z) = a * plane ν s z := by
  simp [plane, mul_add, mul_assoc]

theorem RecoveringLaw.weights_preserving (h : RecoveringLaw π ν)
    (hm : (π : Measure Environment) = iid μ) :
    MeasurePreserving weights (ν : Measure State) (iid μ) :=
  ⟨continuous_weights.measurable, (congrArg ProbabilityMeasure.toMeasure h.marginal).trans hm⟩

/-- Proved simultaneously over the uncountable quadrant by applying lattice
domination to both coordinate floors on the same event. -/
theorem RecoveringLaw.realShape_le_plane (h : RecoveringLaw π ν) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) :
    ∀ᵐ s ∂(ν : Measure State), ∀ z : ℝ × ℝ, 0 ≤ z → Shape.realShape μ z ≤ plane ν s z := by
  filter_upwards [h.shape_le_slope hμ hm hint, h.slope_linear hint] with s hs hlin
  intro z hz
  have ht := ((Shape.floor_ratio (x := z.1) hz.1).mul_const (slope ν (1, 0) s)).add
    ((Shape.floor_ratio (x := z.2) hz.2).mul_const (slope ν (0, 1) s))
  refine le_of_tendsto_of_tendsto' (Shape.realShape_tendsto hμ hz) ht fun n ↦ ?_
  have hd := hs _ (Shape.latticeFloor_nonneg ((n : ℝ) • z))
  rw [hlin] at hd
  simpa only [Shape.lowerShape, Shape.latticeFloor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Int.cast_natCast, add_div, div_mul_eq_mul_div] using
    div_le_div_of_nonneg_right hd (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

/-- Proved simultaneously over starts. No ergodicity of the joint law is used. -/
theorem RecoveringLaw.uniform (h : RecoveringLaw π ν) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) :
    ∀ᵐ s ∂(ν : Measure State), ∀ x : Site,
      Tendsto (Shape.shellError (fun u _ ↦ increment s x (x + u)) (plane ν s)) atTop (𝓝 0) := by
  have hw := (h.weights_preserving hm).quasiMeasurePreserving.ae hμ.ae_weights
  filter_upwards [h.directions hint, h.slope_linear hint, hw, h.dominates] with s hs hl hw hd
  intro x
  refine Shape.uniform_of_rays _ _ (continuous_plane ν s).continuousOn (plane_smul ν s) ?_ ?_
  · intro u v _ _ huv
    have hu : x + u ≤ x + v := add_le_add le_rfl huv
    have hb := (passage_mem_Icc hw hu).1.trans (hd _ _ hu)
    exact (le_add_of_nonneg_right hb).trans_eq (increment_add s _ _ _)
  · intro v _
    simpa only [plane, hl v, add_comm x] using hs v x

/-- Both minimizing choices are allowed at a tie. -/
def RecoveringPath (s : State) (γ : ℕ → Site) : Prop :=
  ∀ n, Step (γ n) (γ (n + 1)) ∧ increment s (γ n) (γ (n + 1)) = weights s (γ n)

theorem recovering_ray (hs : ∀ v, Update v s) (x : Site) : RecoveringPath s (ray s x) := by
  intro n
  refine ⟨ray_step _ _ _, ?_⟩
  rw [ray, ray, Function.iterate_succ_apply']
  exact next_eq (hs _)

theorem RecoveringPath.prefix (hγ : RecoveringPath s γ) (n : ℕ) :
    ∃ p : Path (γ 0) (γ n), p.departure (weights s) = increment s (γ 0) (γ n) := by
  induction n with
  | zero => exact ⟨Path.nil _, (sub_self _).symm⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.append (Path.cons (hγ n).1 (Path.nil _)), ?_⟩
    rw [Path.departure_append, Path.departure_cons, Path.departure_nil, add_zero,
      hp, ← (hγ n).2, increment_add]

theorem RecoveringPath.nonneg (hγ : RecoveringPath s γ) (n : ℕ) : 0 ≤ γ n - γ 0 :=
  sub_nonneg.mpr (hγ.prefix n).choose.le

theorem RecoveringPath.length (hγ : RecoveringPath s γ) (n : ℕ) :
    layer (γ n - γ 0) = n := by
  have he (x y : Site) : layer (x - y) = layer x - layer y := by simp [layer]; ring
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [he] at ih
    rw [he, (hγ n).1.layer_eq, Nat.cast_succ]
    omega

theorem RecoveringPath.score_eq (hγ : RecoveringPath s γ) (hs : ∀ v, Update v s) (n : ℕ) :
    Shape.score (weights s) (γ 0) (hγ.nonneg n) =
      increment s (γ 0) (γ 0 + (γ n - γ 0)) := by
  obtain ⟨p, hp⟩ := hγ.prefix n
  have he := le_antisymm (passage_le_increment hs p.le) (hp ▸ p.departure_le (weights s))
  simpa only [Shape.score, add_sub_cancel] using he

/-- A subsequential limit of the displacement divided by the number of steps. -/
def AccumulationDirection (γ : ℕ → Site) (z : ℝ × ℝ) : Prop :=
  ∃ m : ℕ → ℕ, StrictMono m ∧
    Tendsto (fun j ↦ Shape.scaled (m j) (γ (m j) - γ 0)) atTop (𝓝 z)

theorem RecoveringPath.exists_direction (hγ : RecoveringPath s γ) :
    ∃ z : ℝ × ℝ, AccumulationDirection γ z := by
  have hm (n : ℕ) : Shape.scaled n (γ n - γ 0) ∈ Set.Icc (0 : ℝ × ℝ) (1, 1) := by
    have hn := hγ.nonneg n
    have hl := hγ.length n
    refine ⟨Shape.scaled_nonneg _ hn, ?_⟩
    rcases n.eq_zero_or_pos with rfl | hp
    · simp [Shape.scaled, Prod.le_def]
    simp only [Shape.scaled, Prod.le_def, div_le_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < n), one_mul]
    simp only [layer, Prod.le_def, Prod.fst_zero, Prod.snd_zero] at hn hl
    exact_mod_cast (show (γ n - γ 0).1 ≤ (n : ℤ) ∧ (γ n - γ 0).2 ≤ (n : ℤ) by omega)
  obtain ⟨z, _, m, h, ht⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨z, m, h, ht⟩


theorem RecoveringPath.direction_mem (hγ : RecoveringPath s γ)
    {z : ℝ × ℝ} (hz : AccumulationDirection γ z) : 0 ≤ z ∧ z.1 + z.2 = 1 := by
  obtain ⟨m, hm, ht⟩ := hz
  refine ⟨isClosed_Ici.mem_of_tendsto ht
    (Eventually.of_forall fun j ↦ Shape.scaled_nonneg _ (hγ.nonneg _)), ?_⟩
  apply tendsto_nhds_unique (ht.fst_nhds.add ht.snd_nhds)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm.tendsto_atTop.eventually (eventually_ne_atTop 0)] with j hj
  simp only [Shape.scaled, ← add_div, ← Int.cast_add]
  change (1 : ℝ) = (layer (γ (m j) - γ 0) : ℝ) / m j
  rw [hγ.length, Int.cast_natCast, div_self (Nat.cast_ne_zero.mpr hj)]

/-- Proved simultaneously for every possible recovering path. The path and
the subsequence of layers can depend on the entire state. -/
theorem RecoveringLaw.contact (h : RecoveringLaw π ν) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (hc : ContinuousOn (Shape.realShape μ) (Set.Ici 0)) :
    ∀ᵐ s ∂(ν : Measure State), ∀ γ, RecoveringPath s γ →
      ∀ z, AccumulationDirection γ z → Shape.realShape μ z = plane ν s z := by
  have hp := (h.weights_preserving hm).quasiMeasurePreserving.ae
    (Shape.ae_uniform hμ _ hc (Shape.realShape_smul hμ) (Shape.realShape_lattice hμ))
  filter_upwards [h.localRule, h.uniform hμ hm hint, hp] with s hs hu hl
  rintro γ hγ z ⟨m, hm', ht⟩
  have ht₁ := Shape.tendsto_of_uniform _ _ hc (Shape.realShape_smul hμ) (hl (γ 0))
    hm'.tendsto_atTop (fun j ↦ hγ.nonneg (m j)) (fun j ↦ hγ.length (m j)) ht
  have ht₂ := Shape.tendsto_of_uniform _ _ (continuous_plane ν s).continuousOn (plane_smul ν s)
    (hu (γ 0)) hm'.tendsto_atTop (fun j ↦ hγ.nonneg (m j)) (fun j ↦ hγ.length (m j)) ht
  exact tendsto_nhds_unique (ht₁.congr fun j ↦ congrArg (· / (m j : ℝ)) (hγ.score_eq hs _)) ht₂

/-- A contact on the unit simplex exists even when several paths recover. -/
theorem RecoveringLaw.exists_contact (h : RecoveringLaw π ν) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (hc : ContinuousOn (Shape.realShape μ) (Set.Ici 0)) :
    ∀ᵐ s ∂(ν : Measure State), ∃ z : ℝ × ℝ,
      0 ≤ z ∧ z.1 + z.2 = 1 ∧ Shape.realShape μ z = plane ν s z := by
  filter_upwards [h.localRule, h.contact hμ hm hint hc] with s hs hct
  have hray := recovering_ray hs 0
  obtain ⟨z, hz⟩ := hray.exists_direction
  obtain ⟨hn, hl⟩ := hray.direction_mem hz
  exact ⟨z, hn, hl, hct _ hray _ hz⟩

end LPP.Stationary

