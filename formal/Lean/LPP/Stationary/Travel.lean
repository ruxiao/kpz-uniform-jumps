module

public import LPP.Stationary.RewardIntegral

/-!
# Changes of parameter for the crossing integral, p. 32

A crossing depends only on points visited by the curve and on its endpoint.
This remains true when a monotone parameter is constant on subintervals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary

variable {I J I' J' φ r : ℝ → ℝ} {C a b c d : ℝ}

/-- Changing the outputs away from the parameter interval has no effect. -/
theorem travel_congr (hab : a ≤ b) (hi : EqOn I I' (Icc a b)) (hj : EqOn J J' (Icc a b)) :
    travel φ C I J a b = travel φ C I' J' a b := by
  have he (t : ℝ) (ψ : ℝ → ℝ) :
      (ψ ∘ I) '' {x | x ∈ Icc a b ∧ J x < t} =
        (ψ ∘ I') '' {x | x ∈ Icc a b ∧ J' x < t} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxj⟩, rfl⟩
      exact ⟨x, ⟨hx, (hj hx) ▸ hxj⟩, congrArg ψ (hi hx).symm⟩
    · rintro ⟨x, ⟨hx, hxj⟩, rfl⟩
      exact ⟨x, ⟨hx, (hj hx).symm ▸ hxj⟩, congrArg ψ (hi hx)⟩
  unfold travel crossingReward levelReward terminalReward
  simp_rw [he, hi (right_mem_Icc.mpr hab), hj (right_mem_Icc.mpr hab)]

/-- An increasing reparametrization that covers the target interval. -/
theorem travel_reparam (hab : a ≤ b) (hr : Monotone r) (he : r '' Icc a b = Icc c d) :
    travel φ C (I ∘ r) (J ∘ r) a b = travel φ C I J c d := by
  have hb : r b ∈ Icc c d := he ▸ mem_image_of_mem r (right_mem_Icc.mpr hab)
  have hd : d ∈ r '' Icc a b := he.symm ▸ right_mem_Icc.mpr (hb.1.trans hb.2)
  obtain ⟨x, hx, hxd⟩ := hd
  have hrb : r b = d := le_antisymm hb.2 (hxd ▸ hr hx.2)
  unfold travel
  simp_rw [← crossingReward_image, he, hrb]

/-- A continuous increasing parameter covers the interval between its endpoints. -/
theorem travel_reparam_of_continuous (hab : a ≤ b) (hc : Continuous r) (hr : Monotone r) :
    travel φ C (I ∘ r) (J ∘ r) a b = travel φ C I J (r a) (r b) :=
  travel_reparam hab hr (hc.continuousOn.image_Icc_of_monotoneOn hab (hr.monotoneOn _))

/-- Splitting a monotone curve at an intermediate parameter. -/
theorem travel_add (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hi : Continuous I) (hj : Continuous J) (hI : Monotone I) (hJ : Monotone J)
    (hac : a ≤ c) (hcb : c ≤ b) :
    travel φ C I J a b = travel φ C I J a c + travel φ C I J c b := by
  have h (t : ℝ) :
      crossingReward I J t (fun i => C - φ (t - i)) (Icc a b) b =
      crossingReward I J t (fun i => C - φ (t - i)) (Icc a c) c +
      crossingReward I J t (fun i => C - φ (t - i)) (Icc c b) b := by
    rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact crossingReward_union (travel_test_mono hm _ t) (travel_test_nonneg hb t)
      (travel_test_bdd hb t) (right_mem_Icc.mpr hac) (left_mem_Icc.mpr hcb)
      (fun _ hr => hI hr.2) (fun _ hr => hJ hr.1) _ _
  unfold travel
  simp_rw [h]
  exact integral_add (integrable_crossingReward hφ hm hb hi hj hI hJ hac)
    (integrable_crossingReward hφ hm hb hi hj hI hJ hcb)

end LPP.Stationary
