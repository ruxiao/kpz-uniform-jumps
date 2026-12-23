module

public import LPP.Stationary.Reassemble
public import LPP.Stationary.Iteration
import Mathlib.Tactic.Linarith

/-! # The one-row expectation inequality, pp. 32–34 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary.Coupling

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r i j : ℤ} {ω : Environment}
  {p q C : ℝ} {φ : ℝ → ℝ} {s : ℕ}

private theorem mean_four {f g h k b : Environment → ℝ} (e : Equiv.Perm Site)
    (hf : Integrable f (iid μ)) (hg : Integrable g (iid μ))
    (hh : Integrable h (iid μ)) (hk : Integrable k (iid μ))
    (he : b =ᵐ[iid μ] fun ω => f ω + g (permute e ω) - h ω - k ω)
    (hb : Integrable b (iid μ) → (∫ ω, b ω ∂iid μ) ≤ 0) :
    (∫ ω, f ω ∂iid μ) + (∫ ω, g ω ∂iid μ) ≤ (∫ ω, h ω ∂iid μ) + ∫ ω, k ω ∂iid μ := by
  have hc : Integrable (g ∘ permute e) (iid μ) :=
    ((iid_permute μ e).integrable_comp hg.aestronglyMeasurable).mpr hg
  have h0 := hb ((((hf.add hc).sub hh).sub hk).congr he.symm)
  have h1 := integral_sub ((hf.add hc).sub hh) hk
  have h2 := integral_sub (hf.add hc) hh
  have h3 := integral_add hf hc
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply] at h1 h2 h3
  rw [integral_congr_ae he,h1,h2,h3,integral_permute μ e hg] at h0
  linarith only [h0]

theorem piece_integrable (hμ : ConditionB μ) (hp : (∫ z, z ∂μ) < p)
    (hφ : Continuous φ) (hmon : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hm : m ≤ 0) (r : ℤ) (s : ℕ) (i j : ℤ) :
    Integrable (piece φ C p (Shape.price μ p) m r s i j) (iid μ) := by
  have h0 : -((-m).toNat : ℤ) = m := by omega
  have hi := integrable_segmentTravel hμ hp hφ hmon hb (-m).toNat s i j r
  rw [h0] at hi
  exact hi

theorem mean_step (hμ : ConditionB μ) (hp : (∫ z, z ∂μ) < p)
    (hφ : Continuous φ) (hmon : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hm : m < 0) (hji : j ≤ i) (r : ℤ) (s : ℕ) :
    (∫ ω, extra φ C p (Shape.price μ p) m (r+1) r s i j ω ∂iid μ) +
        (∫ ω, piece φ C p (Shape.price μ p) (m+1) r (s+1) i j ω ∂iid μ) ≤
      (∫ ω, piece φ C p (Shape.price μ p) m r s i j ω ∂iid μ) +
        ∫ ω, extra φ C p (Shape.price μ p) m r r s i j ω ∂iid μ := by
  have he := integrable_extra hμ hφ hmon hb p (Shape.price μ p) m
  have hi {m : ℤ} (h : m ≤ 0) := piece_integrable hμ hp hφ hmon hb h
  refine mean_four (insertPerm hm r) (he (r+1) r s i j) (hi (m := m+1) (by omega) r (s+1) i j)
    (hi hm.le r s i j) (he r r s i j) ?_
    (rowBalance_mean (r := r) (s := s) hμ hp hm hji hφ hmon hb)
  filter_upwards [ae_optimal hμ hp, hμ.ae_weights,
    (iid_permute μ (insertPerm hm r)).quasiMeasurePreserving.ae
      (ae_optimal hμ hp)] with ω ho hw ha
  apply decompose hm ho hw ha _ φ C
  have h0 : -((-(m+1)).toNat : ℤ) = m+1 := by omega
  have h1 := (ho.translation_bounds hw (translation_price_nonneg hμ hp) (-(m+1)).toNat r).1
  dsimp only at h1
  rw [h0] at h1
  exact h1

/-- The discrete divergence inequality needed by the finite sum argument. -/
theorem one_row (hμ : ConditionB μ) (hp : (∫ z, z ∂μ) < p)
    (φ : ℝ → ℝ) (C : ℝ) (i j : ℤ) (hji : j < i)
    (hφ : Continuous φ) (hmon : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (t s : ℕ) :
    ∃ E : ℤ → ℝ, (∀ r, 0 ≤ E r) ∧ E j = 0 ∧
      ∀ r, E (r+1) + averagedSegment μ φ C p i j t (s+1) r ≤
        averagedSegment μ φ C p i j (t+1) s r + E r := by
  let m : ℤ := -((t+1 : ℕ) : ℤ)
  have hm : m < 0 := by unfold m; omega
  have ht : m+1 = -(t : ℤ) := by unfold m; omega
  refine ⟨fun r => ∫ ω, extra φ C p (Shape.price μ p) m r r s i j ω ∂iid μ, ?_, ?_, ?_⟩
  · intro r
    exact integral_nonneg_of_ae (hμ.ae_weights.mono fun _ hw => extra_nonneg hb hw r)
  · apply integral_eq_zero_of_ae
    exact hμ.ae_weights.mono fun _ hw => extra_last hφ hmon hb hw _ _ _ _ _ _ _
  · intro r
    have he := mean_step hμ hp hφ hmon hb hm hji.le r s
    rw [extra_independent hμ hp hφ hmon hb hm (r+1) r (r+1) s i j, ht] at he
    exact he

end LPP.Stationary.Coupling
