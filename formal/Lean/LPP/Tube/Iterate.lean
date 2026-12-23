module

public import LPP.Tube.StripBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterating the strip estimate, p. 47

Instead of indexing all itineraries at once, sum over just the first
entrance interval and use independence of the remaining upper rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube
open LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem join_sum_le (m : ℤ) {F G : (Site → ℝ) → ℝ≥0∞}
    {U : ℤ → (Site → ℝ) → ℝ≥0∞} {c : ℤ → ℝ≥0∞} {a b r : ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (hU : ∀ i, Measurable (U i))
    (ha : (∫⁻ ω, G ω ∂iid μ) ≤ a) (hb : ∀ i, (∫⁻ ω, U i ω ∂iid μ) ≤ b)
    (hr : ∑' i, c i ≤ r)
    (h : ∀ ω η, F (joinRows m (ω,η)) ≤
      ∑' i : ℤ, c i * G ω * U i (translate (0,m) η)) :
    (∫⁻ ω, F ω ∂iid μ) ≤ r * a * b := by
  let P := (iid μ).prod (iid μ)
  have hj := joinRows_preserving μ m
  have ht := iid_translate μ (0,m)
  have he := lintegral_map (μ := P) hF hj.measurable
  rw [hj.map_eq] at he
  let f (i : ℤ) (z : (Site → ℝ) × (Site → ℝ)) :=
    c i * G z.1 * U i (translate (0,m) z.2)
  have hf (i) : Measurable (f i) :=
    (measurable_const.mul (hG.comp measurable_fst)).mul
      ((hU i).comp (ht.measurable.comp measurable_snd))
  have hi (i) : (∫⁻ z, f i z ∂P) ≤ c i * a * b := by
    have hmap := lintegral_map (μ := iid μ) (hU i) ht.measurable
    rw [ht.map_eq] at hmap
    unfold f P
    rw [lintegral_prod_mul (f := fun ω => c i * G ω) (g := fun η => U i (translate (0,m) η))
      (measurable_const.mul hG).aemeasurable
      ((hU i).comp ht.measurable).aemeasurable, lintegral_const_mul _ hG, ← hmap]
    exact mul_le_mul' (mul_le_mul' le_rfl ha) (hb i)
  have hh : (∫⁻ z, F (joinRows m z) ∂P) ≤ ∫⁻ z, ∑' i, f i z ∂P :=
    lintegral_mono fun z => h z.1 z.2
  rw [lintegral_tsum (fun i => (hf i).aemeasurable)] at hh
  refine he.le.trans (hh.trans ((tsum_le_tsum hi).trans ?_))
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  exact mul_le_mul' (mul_le_mul' hr le_rfl) le_rfl

end LPP.Tube
