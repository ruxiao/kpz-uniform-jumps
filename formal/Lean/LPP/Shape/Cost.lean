module

public import LPP.Paths.Rows
public import LPP.Shape.Expectation
import Mathlib.Tactic.Linarith

/-! # Endpoint costs, pp. 36–37
The first bound of (3.4) is stated on the lattice, before using homogeneity
to rewrite the shape term as m G(y/m).
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m i j : ℤ}

def cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (p q : ℝ) (hm : 0 < m) (hj : 0 ≤ j) : ℝ :=
  -(∫ ω, endpointValue ω p q hm hj ∂iid μ)

theorem integrable_endpoint (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (h : i ≤ j) :
    Integrable (fun ω => endpointValue ω p q hm h) (iid μ) := by
  have hw : Integrable (fun ω : Site → ℝ => ω (j, m - 1)) (iid μ) := by
    apply Integrable.of_bound (measurable_pi_apply _).aestronglyMeasurable 1
    filter_upwards [hμ.ae_weights] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hω _).1]
    exact (hω _).2
  exact (((hμ.integrable_passage _).add hw).sub (integrable_const _)).sub (integrable_const _)

theorem cost_lower (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (hj : 0 ≤ j) :
    p * j + q * m - g μ (u := (j,m)) ⟨hj,hm.le⟩ ≤ cost μ p q hm hj := by
  have hxy : (0 : Site) ≤ (j, m - 1) := ⟨hj, by change 0 ≤ m - 1; omega⟩
  have hv : (0 : Site) ≤ (j, m) := ⟨hj,hm.le⟩
  have hu (ω : Site → ℝ) : endpointValue ω p q hm hj ≤
      passage ω hv - p * j - q * m := by
    simpa [north, endpointValue, rowValue] using rowValue_le_passage ω p q hxy
  have hb := hμ.integrable_passage hv
  have he := integral_mono (integrable_endpoint hμ p q hm hj)
    ((hb.sub (integrable_const (p * j))).sub (integrable_const (q * m))) hu
  rw [integral_sub' (hb.sub (integrable_const _)) (integrable_const _),
    integral_sub' hb (integrable_const _)] at he
  simp only [integral_const, probReal_univ, one_smul] at he
  have hg : (∫ ω, passage ω hv ∂iid μ) ≤ g μ hv := by
    simpa [expected, meanPassage] using expected_div_le_shape hμ hv (n := 1) one_ne_zero
  unfold cost
  linarith only [he, hg]

theorem cost_nonneg (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (hj : 0 ≤ j)
    (hs : g μ (u := (j,m)) ⟨hj,hm.le⟩ ≤ p * j + q * m) : 0 ≤ cost μ p q hm hj :=
  (sub_nonneg.mpr hs).trans (cost_lower hμ p q hm hj)

theorem mean_endpoint_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] (p q : ℝ)
    (hm : 0 < m) (hj : 0 ≤ j) :
    (∫ ω, endpointValue ω p q hm (show 1 ≤ j+1 by omega) ∂iid μ) =
      -cost μ p q hm hj := by
  have hf : Measurable (fun ω => endpointValue ω p q hm hj) :=
    measurable_rowValue_of_rows (W := id) p q _ fun v _ _ => measurable_pi_apply v
  have he := integral_map_of_stronglyMeasurable (iid_translate μ (1,0)).measurable
    (μ := iid μ) hf.stronglyMeasurable
  rw [(iid_translate μ (1,0)).map_eq] at he
  rw [cost, neg_neg, he]
  apply integral_congr_ae
  filter_upwards with ω
  simp [endpointValue, rowValue, passage_translate, translate, Prod.mk_add_mk]

theorem cost_convex (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (hj : 0 ≤ j) :
    2 * cost μ p q hm (show 0 ≤ j+1 by omega) ≤
      cost μ p q hm hj + cost μ p q hm (show 0 ≤ j+1+1 by omega) := by
  have hb : (1 : ℤ) ≤ j + 1 := by omega
  have hc : j + 1 ≤ j + 1 + 1 := by omega
  have ha : (0 : ℤ) ≤ 1 := by omega
  have h₁ := integrable_endpoint hμ p q hm (ha.trans (hb.trans hc))
  have h₂ := integrable_endpoint hμ p q hm hb
  have h₃ := integrable_endpoint hμ p q hm (ha.trans hb)
  have h₄ := integrable_endpoint hμ p q hm (hb.trans hc)
  have he := integral_mono (h₁.add h₂) (h₃.add h₄)
    (fun ω => endpointValue_four_point ω p q hm ha hb hc)
  rw [integral_add' h₁ h₂, integral_add' h₃ h₄, mean_endpoint_shift μ p q hm hj,
    mean_endpoint_shift μ p q hm (ha.trans hb)] at he
  unfold cost at *
  linarith only [he]

end LPP.Shape
