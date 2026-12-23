module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith

/-!
# Working conditionally on the weight array, p. 51

Use regular conditional laws separately at each label. Almost every fiber
contains states on both sides of the conditional mean with any given
full-measure property.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory

namespace LPP.Directional

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq E]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {π : Measure E} [IsProbabilityMeasure π]
  {w : Ω → E} {P : Ω → Prop}

/-- Conditional on the weights b, the state lies above b and has P. -/
theorem fiber_full (hw : MeasurePreserving w ν π) (hP : ∀ᵐ s ∂ν, P s) :
    ∀ᵐ b ∂π, ∀ᵐ s ∂condDistrib id w ν b, w s = b ∧ P s := by
  have h := condDistrib_comp_map hw.measurable.aemeasurable
    (aemeasurable_id (μ := ν))
  rw [hw.map_eq, Measure.map_id] at h
  have hp : ∀ᵐ b ∂π, ∀ᵐ s ∂condDistrib id w ν b, P s :=
    Measure.ae_ae_of_ae_comp (by rwa [h])
  have hg : ∀ᵐ b ∂π, ∀ᵐ s ∂condDistrib id w ν b, w s = b := by
    apply Measure.ae_ae_of_ae_compProd (p := fun z => w z.2 = z.1)
    have he := compProd_map_condDistrib hw.measurable.aemeasurable
      (aemeasurable_id (μ := ν))
    rw [hw.map_eq] at he
    rw [he]
    apply (ae_map_iff (hw.measurable.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hw.measurable.comp measurable_snd) measurable_fst)).mpr
    exact ae_of_all _ fun _ => rfl
  filter_upwards [hg,hp] with b hb hpb using hb.and hpb

theorem fiber_exists (hw : MeasurePreserving w ν π) (hP : ∀ᵐ s ∂ν, P s) :
    ∀ᵐ b ∂π, ∃ s, w s = b ∧ P s :=
  (fiber_full hw hP).mono fun _ hb => hb.exists

theorem fiber_mean (hw : MeasurePreserving w ν π) (hP : ∀ᵐ s ∂ν, P s)
    {f : Ω → ℝ} (hf : Integrable f ν) :
    ∃ g : E → ℝ, Integrable g π ∧ (∫ b, g b ∂π) = (∫ s, f s ∂ν) ∧
      (∀ᵐ b ∂π, (∃ s, w s = b ∧ P s ∧ f s ≤ g b) ∧
        (∃ s, w s = b ∧ P s ∧ g b ≤ f s)) := by
  let κ := condDistrib id w ν
  have h : κ ∘ₘ π = ν := by
    have he := condDistrib_comp_map hw.measurable.aemeasurable
      (aemeasurable_id (μ := ν))
    rwa [hw.map_eq, Measure.map_id] at he
  have hi : Integrable f (κ ∘ₘ π) := h.symm ▸ hf
  have hi' := hi
  rw [Measure.comp_eq_comp_const_apply] at hi'
  refine ⟨fun b => ∫ s, f s ∂κ b, hi'.integral_comp, ?_, ?_⟩
  · conv_rhs => rw [← h, Measure.comp_eq_comp_const_apply]
    exact (Kernel.integral_comp hi').symm
  filter_upwards [fiber_full hw hP, Measure.ae_integrable_of_integrable_comp hi] with b hb hfb
  obtain ⟨x,hx,hx'⟩ := exists_notMem_null_le_integral hfb (ae_iff.mp hb)
  obtain ⟨y,hy,hy'⟩ := exists_notMem_null_integral_le hfb (ae_iff.mp hb)
  have hbx : w x = b ∧ P x := not_not.mp hx
  have hby : w y = b ∧ P y := not_not.mp hy
  exact ⟨⟨x,hbx.1,hbx.2,hx'⟩, ⟨y,hby.1,hby.2,hy'⟩⟩

/-- A nonnegative upper bound with arbitrarily small expectation gives
arbitrarily small witnesses a.s., even for a relation without a supplied
measurability proof. -/
theorem small_witness_ae {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {R : X → ℝ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∃ f : X → ℝ, Integrable f ρ ∧ (∫ x, f x ∂ρ) < δ ∧
      ∀ᵐ x ∂ρ, 0 ≤ f x ∧ R x (f x)) :
    ∀ᵐ x ∂ρ, ∀ ε : ℝ, 0 < ε → ∃ a, a < ε ∧ R x a := by
  have hε (ε : ℝ) (he : 0 < ε) : ∀ᵐ x ∂ρ, ∃ a, a < ε ∧ R x a := by
    rw [ae_iff]
    let A := {x | ¬ ∃ a, a < ε ∧ R x a}
    by_contra hn
    have hA : 0 < ρ.real A := ENNReal.toReal_pos hn (measure_ne_top _ _)
    obtain ⟨f,hi,hf,ha⟩ := h (ε * ρ.real A) (mul_pos he hA)
    have hsub : A ≤ᵐ[ρ] {x | ε ≤ f x} := by
      filter_upwards [ha] with x hx
      exact fun hx' => le_of_not_gt fun hlt => hx' ⟨_, hlt, hx.2⟩
    have hm : ρ.real A ≤ ρ.real {x | ε ≤ f x} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    exact hf.not_ge ((mul_le_mul_of_nonneg_left hm he.le).trans
      (mul_meas_ge_le_integral_of_nonneg (ha.mono fun _ hx => hx.1) hi ε))
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => hε (1 / ((n:ℝ)+1)) (by positivity))]
    with x hx ε he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  obtain ⟨a,ha,hr⟩ := hx n
  exact ⟨a,ha.trans hn,hr⟩

end LPP.Directional
