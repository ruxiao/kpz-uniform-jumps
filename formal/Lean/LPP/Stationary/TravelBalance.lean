module

public import LPP.Stationary.Travel
public import LPP.Stationary.Segments

/-!
# Integrated comparison for the two paths, pp. 32–33

The four segments are kept separate because the first and the last are
boundary terms when summing over sites. Integrate the paired inequality
before taking expectations in the weights.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary.Segments

theorem continuous_graph (b w : ℝ) : Continuous (graph b w) :=
  continuous_id.prodMk ((continuous_const.max continuous_id).add continuous_const)

theorem monotone_graph (b w : ℝ) : Monotone (graph b w) :=
  fun _ _ h => ⟨h, add_le_add (max_le_max le_rfl h) le_rfl⟩

theorem continuous_flat (z : ℝ) : Continuous (flat z) :=
  continuous_id.prodMk continuous_const

theorem monotone_flat (z : ℝ) : Monotone (flat z) :=
  fun _ _ h => ⟨h, le_rfl⟩

theorem continuous_up (x : ℝ) : Continuous (up x) :=
  continuous_const.prodMk continuous_id

theorem monotone_up (x : ℝ) : Monotone (up x) :=
  fun _ _ h => ⟨le_rfl, h⟩

/-- Signed contributions of the four segments after integration over output levels. -/
def travelBalance (φ : ℝ → ℝ) (C : ℝ) (I J : ℝ × ℝ → ℝ) (a b w u : ℝ) : ℝ :=
  travel φ C (I ∘ graph b w) (J ∘ graph b w) a (a+u) +
    travel φ C (I ∘ graph b w) (J ∘ graph b w) (a+u) (b+u) -
    travel φ C (I ∘ flat (b+w)) (J ∘ flat (b+w)) a (b+w) -
    travel φ C (I ∘ up (b+w)) (J ∘ up (b+w)) (b+w) (b+w+u)

variable {φ : ℝ → ℝ} {C a b w u : ℝ} {I J : ℝ × ℝ → ℝ}

theorem integral_balance (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hi : Continuous I) (hj : Continuous J) (hI : Monotone I) (hJ : Monotone J)
    (hab : a ≤ b) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    Integrable (fun t => balance I J t (fun i => C - φ (t - i)) a b w u) volume ∧
    (∫ t : ℝ, balance I J t (fun i => C - φ (t - i)) a b w u) =
      travelBalance φ C I J a b w u := by
  have hseg {γ : ℝ → ℝ × ℝ} (hc : Continuous γ) (hg : Monotone γ) {x y : ℝ} (hxy : x ≤ y) :
      Integrable (fun t => along I J t (fun i => C - φ (t - i)) γ x y) volume :=
    integrable_crossingReward hφ hm hb (hi.comp hc) (hj.comp hc) (hI.comp hg) (hJ.comp hg) hxy
  have h₁ := hseg (continuous_graph b w) (monotone_graph b w) (le_add_of_nonneg_right (a := a) hu)
  have h₂ := hseg (continuous_graph b w) (monotone_graph b w) (add_le_add hab (le_refl u))
  have h₃ := hseg (continuous_flat (b+w)) (monotone_flat (b+w)) (hab.trans (le_add_of_nonneg_right hw))
  have h₄ := hseg (continuous_up (b+w)) (monotone_up (b+w))
    (le_add_of_nonneg_right (a := b+w) hu)
  refine ⟨((h₁.add h₂).sub h₃).sub h₄, ?_⟩
  unfold balance
  have h₁₂₃ := integral_sub (h₁.add h₂) h₃
  have h₁₂₃₄ := integral_sub ((h₁.add h₂).sub h₃) h₄
  simp only [Pi.add_apply, Pi.sub_apply] at h₁₂₃ h₁₂₃₄
  rw [h₁₂₃₄, h₁₂₃, integral_add h₁ h₂]
  rfl

/-- Paired deterministic comparison integrated over all levels. -/
theorem travelBalance_pair (ho : OrderedOutputs I J) (hi : Continuous I) (hj : Continuous J)
    (hI : Monotone I) (hJ : Monotone J)
    (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hab : a ≤ b) (hw : w ∈ Icc (1 : ℝ) 2) (hu : u ∈ Icc (1 : ℝ) 2) :
    travelBalance φ C I J a b w u + travelBalance φ C I J a b u w ≤ 0 := by
  have hw' := zero_le_one.trans hw.1
  have hu' := zero_le_one.trans hu.1
  obtain ⟨hw₁, hw₂⟩ := integral_balance hφ hm hb hi hj hI hJ hab hw' hu'
  obtain ⟨hu₁, hu₂⟩ := integral_balance hφ hm hb hi hj hI hJ hab hu' hw'
  rw [← hw₂, ← hu₂, ← integral_add hw₁ hu₁]
  exact integral_nonpos fun t => balance_pair ho hI hJ (travel_test_mono hm _ t)
    (travel_test_nonneg hb t) (travel_test_bdd hb t) t hab hw hu

end LPP.Stationary.Segments
