module

public import LPP.LowerTail.Short
public import LPP.LowerTail.ScalesWidth
import Mathlib.Tactic.Linarith

/-! # Upper tail for the best starting point in a block, p. 42

Conditional on the upper slab, a single winning starting point suffices.
Its mean cost is at most twice the reference scale. This gives a direct
bound without a measurable maximizing selection.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r : ℤ} {p q T : ℝ}

def bandExcess (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (hm : 0 < m) (hr : 0 < r) (T : ℝ) : Set (Site → ℝ) :=
  {η | ∃ i ∈ costBand μ p hm (costScale μ p hm),
    (2+T) * costScale μ p hm < freeScore p (price μ p) hr (translate (i,m) η)}

theorem measurableSet_bandExcess (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (hm : 0 < m) (hr : 0 < r) (T : ℝ) : MeasurableSet (bandExcess μ p hm hr T) := by
  unfold bandExcess
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_
    (measurableSet_lt measurable_const ((measurable_freeScore _ _ _).comp
      (iid_translate μ (i,m)).measurable))
  by_cases h : i ∈ costBand μ p hm (costScale μ p hm) <;> simp [h]

private theorem band_fiber (hμ : ConditionB μ) (_hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (T : ℝ)
    (η : Site → ℝ) (he : η ∈ bandExcess μ p hm hr T)
    (ha : ∀ i : ℕ, ∃ j : ℕ, freeScore p (price μ p) hr (translate (i,m) η) =
      endpointValue (translate (i,m) η) p (price μ p) hr (Int.natCast_nonneg j))
    (hf : ∀ᵐ ω ∂iid μ, freeValue (joinRows m (ω,η)) p (price μ p) (add_pos hm hr) =
      ↑(freeScore p (price μ p) (add_pos hm hr) (joinRows m (ω,η))))
    (hi : Integrable (fun ω => |freeScore p (price μ p) (add_pos hm hr)
      (joinRows m (ω,η))|) (iid μ)) :
    T * costScale μ p hm ≤ ∫ ω, |freeScore p (price μ p) (add_pos hm hr)
      (joinRows m (ω,η))| ∂iid μ := by
  obtain ⟨i,hi',hu⟩ := he
  obtain ⟨j,hj⟩ := ha i
  let a := freeScore p (price μ p) hr (translate (i,m) η)
  have h₁ := integrable_endpoint hμ p (price μ p) hm (Int.natCast_nonneg i)
  refine le_trans ?_ (integral_mono_ae (h₁.add (integrable_const a)) hi ?_)
  · rw [integral_add' h₁ (integrable_const a), integral_const, probReal_univ, one_smul]
    change endpointCost μ p hm i ≤ 2 * costScale μ p hm at hi'
    unfold endpointCost cost at hi'
    unfold a
    linarith only [hu,hi']
  · filter_upwards [hf] with ω hω
    have h := (endpoint_joinRows ω η p (price μ p) hm hr i j).trans
      ((free_le_iff hω _).mp le_rfl (i+j))
    rw [← hj] at h
    exact h.trans (le_abs_self _)

theorem bandExcess_mul (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (T : ℝ) :
    (iid μ).real (bandExcess μ p hm hr T) * (T * costScale μ p hm) ≤
      freeAbsMean μ p (add_pos hm hr) := by
  let f := fun ω => |freeScore p (price μ p) (add_pos hm hr) ω|
  let F := joinRows m ∘ Prod.swap
  have hj : MeasurePreserving F ((iid μ).prod (iid μ)) (iid μ) :=
    (joinRows_preserving μ m).comp Measure.measurePreserving_swap
  have hfm : Measurable f := by
    simpa only [Real.norm_eq_abs] using (measurable_freeScore p (price μ p) (add_pos hm hr)).norm
  have hi := (hj.integrable_comp hfm.aestronglyMeasurable).mpr
    (freeScore_spec hμ hp (add_pos hm hr)).2.1.abs
  have he : freeAbsMean μ p (add_pos hm hr) =
      ∫ η, ∫ ω, f (joinRows m (ω,η)) ∂iid μ ∂iid μ := by
    have h := integral_map_of_stronglyMeasurable hj.measurable
      (μ := (iid μ).prod (iid μ)) hfm.stronglyMeasurable
    rw [hj.map_eq] at h
    exact h.trans (integral_prod _ hi)
  have hfull := hj.quasiMeasurePreserving.ae (freeScore_spec hμ hp (add_pos hm hr)).1
  have hA := measurableSet_bandExcess μ p hm hr T
  have hI := (integrable_const (μ := iid μ) (T * costScale μ p hm)).indicator hA
  rw [he, ← smul_eq_mul, ← integral_indicator_const _ hA]
  apply integral_mono_ae hI hi.integral_prod_left
  filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hfull,
    ae_all_iff.mpr (fun i : ℕ => (iid_translate μ (i,m)).quasiMeasurePreserving.ae
      (freeScore_attained hμ hp hr))] with η hiη hf ha
  by_cases hx : η ∈ bandExcess μ p hm hr T
  · rw [indicator_of_mem hx]
    exact band_fiber hμ hp hm hr T η hx ha hf hiη
  · rw [indicator_of_notMem hx]
    exact integral_nonneg fun _ => abs_nonneg _

end LPP.LowerTail
