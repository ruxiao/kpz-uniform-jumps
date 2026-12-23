module

public import LPP.Shape.Uniform
public import LPP.Shape.Continuity
public import LPP.Shape.Entropy
public import LPP.Shape.Symmetry

/-! # The shape theorem on the entire quadrant, pp. 29–30 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem continuousOn_realShape (hμ : ConditionB μ) : ContinuousOn (realShape μ) (Ici 0) := by
  obtain ⟨H, hc, h0, h1, hb⟩ := entropy_bound hμ
  exact continuousOn_of_bounds hμ (fun _ => mean_le_shape hμ) hc h0 h1 hb

theorem continuousOn_crossSection (hμ : ConditionB μ) :
    ContinuousOn (crossSection μ) (Ici 0) :=
  (continuousOn_realShape hμ).comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hx => ⟨hx, zero_le_one⟩)

theorem continuousOn_simplex (hμ : ConditionB μ) :
    ContinuousOn (simplex μ) (Icc 0 1) :=
  (continuousOn_realShape hμ).comp
    (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
    (fun _ hx => ⟨hx.1, sub_nonneg.mpr hx.2⟩)

theorem simplex_bounds (hμ : ConditionB μ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    simplex μ v ∈ Icc (∫ x, x ∂μ) 1 := by
  obtain ⟨H, hc, -, -, hb⟩ := entropy_bound hμ
  have hz : (0 : ℝ × ℝ) ≤ (v, 1-v) := ⟨hv.1, sub_nonneg.mpr hv.2⟩
  have hl := (realShape_bounds hμ (fun _ => mean_le_shape hμ) hc hb hz (by dsimp; linarith)).1
  have he : v + (1-v) = 1 := by ring
  exact ⟨by simpa [simplex, he] using hl, by simpa [simplex, he] using (realShape_mem hμ hz).2⟩

theorem realShape_unit (hμ : ConditionB μ) :
    realShape μ (1,0) = ∫ x, x ∂μ := by
  have hu : (0 : Site) ≤ (1,0) := ⟨zero_le_one, le_rfl⟩
  simpa [layer] using (realShape_lattice hμ _ hu).trans (shape_axis hμ hu (Or.inr rfl))

theorem crossSection_zero (hμ : ConditionB μ) :
    crossSection μ 0 = ∫ x, x ∂μ :=
  (realShape_transpose hμ (z := (0,1)) ⟨le_rfl, zero_le_one⟩).trans (realShape_unit hμ)

theorem ae_uniform_shape (hμ : ConditionB μ) :
    ∀ᵐ ω ∂iid μ, ∀ x, Tendsto (shellError (fun _ hu => score ω x hu) (realShape μ))
      atTop (𝓝 0) :=
  ae_uniform hμ _ (continuousOn_realShape hμ) (realShape_smul hμ) (realShape_lattice hμ)

theorem mean_uniform_shape (hμ : ConditionB μ) (x : Site) :
    Tendsto (fun n => ∫ ω, shellError (fun _ hu => score ω x hu) (realShape μ) n ∂iid μ)
      atTop (𝓝 0) :=
  mean_uniform hμ _ (continuousOn_realShape hμ) (realShape_smul hμ) (realShape_lattice hμ) x

end LPP.Shape
