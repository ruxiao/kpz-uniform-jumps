module

public import LPP.Stationary.Curves
public import LPP.Stationary.Origins
import Mathlib.Tactic.Linarith

/-! # Ordered outputs from the two-coordinate perturbation, p. 33 -/

@[expose] public section
noncomputable section
open Set

namespace LPP.Stationary

/-- In reversed coordinates, x changes a single site. All sites with
index below it depend monotonically on z and sites above it are fixed. -/
structure TwoSites (h : ℝ × ℝ → ℤ → ℝ) (r : ℤ) : Prop where
  atSite : ∀ x z, h (x,z) r = x
  offSite : ∀ {k}, k ≠ r → ∀ x y z, h (x,z) k = h (y,z) k
  fixed : ∀ {k}, r < k → ∀ x z v, h (x,z) k = h (x,v) k
  mono : ∀ x k, Monotone fun z => h (x,z) k

variable {h : ℝ × ℝ → ℤ → ℝ} {r i j : ℤ} {F G : ℝ × ℝ → ℝ}
  {ω : Environment} {s : ℕ}

theorem TwoSites.x_mono (hc : TwoSites h r) {x y : ℝ} (hxy : x ≤ y) (z : ℝ) (k : ℤ) :
    h (x,z) k ≤ h (y,z) k := by
  by_cases he : k = r
  · rw [he, hc.atSite, hc.atSite]; exact hxy
  · exact (hc.offSite he ..).le

/-- Here j is the smaller column in the reversed coordinates.
F is Qi and G is Qj in the notation of the manuscript. -/
theorem TwoSites.ordered (hc : TwoSites h r) (hji : j ≤ i)
    (hf : ∀ a, IsOutput ω (h a) s i (F a)) (hg : ∀ a, IsOutput ω (h a) s j (G a)) :
    OrderedOutputs F G where
  left z := fun x y hxy => (hf _).mono (hf _) fun k _ => hc.x_mono hxy z k
  right x := fun z v hzv => (hg _).mono (hg _) fun k _ => hc.mono x k hzv
  horizontal z := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    apply (hg _).abs_sub_le (hg _)
    intro k _
    by_cases he : k = r
    · rw [he, hc.atSite, hc.atSite]
    · rw [hc.offSite he x y z, sub_self, abs_zero]
      exact abs_nonneg _
  cross := by
    intro x y v z hxy _ hstrict
    have hright (k : ℤ) (hk : r ≤ k) : h (x,z) k ≤ h (y,v) k := by
      rcases hk.eq_or_lt with he | he
      · rw [← he, hc.atSite, hc.atSite]; exact hxy
      · rw [hc.fixed he x z v]; exact hc.x_mono hxy v k
    rcases s.eq_zero_or_pos with rfl | hs
    · simp only [isOutput_zero] at hf hg
      rw [hg, hg] at hstrict
      have he : j = r := by
        by_contra hne
        exact hstrict.ne (hc.offSite hne ..)
      rw [hf, hf]
      exact hright _ (he ▸ hji)
    obtain ⟨k,hjk,he⟩ := (hg (y,z)).attained hs
    have hkr : k = r := by
      by_contra hne
      rw [hc.offSite hne y x z] at he
      exact hstrict.not_ge (he.trans_le ((hg _).le hs hjk))
    subst k
    obtain ⟨l,hil,hl⟩ := (hf (x,z)).attained hs
    rcases le_total r l with hrl | hlr
    · rw [hl]
      exact (add_le_add le_rfl (hright _ hrl)).trans ((hf _).le hs hil)
    have h1 := (hg (x,z)).le hs (hji.trans hil)
    have h2 := (hf (y,v)).le hs (hil.trans hlr)
    have h3 := origin_four_point ω hs hji hil hlr
    rw [hc.atSite] at he h2
    linarith only [he, hl, hstrict, h1, h2, h3]

end LPP.Stationary
