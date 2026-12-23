module

public import LPP.Stationary.Curves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additivity and exchange for a fixed-level comparison, pp. 32–33

Subtract the terminal reward when the level has not yet been crossed.
On two consecutive increasing segments exactly one contribution can be nonzero.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Stationary

variable {α : Type*} {I J : α → ℝ} {ψ : ℝ → ℝ} {t : ℝ} {S T : Set α}

def terminalReward (I J : α → ℝ) (t : ℝ) (ψ : ℝ → ℝ) (e : α) : ℝ :=
  if J e < t then ψ (I e) else 0

def crossingReward (I J : α → ℝ) (t : ℝ) (ψ : ℝ → ℝ) (S : Set α) (e : α) : ℝ :=
  levelReward I J t ψ S - terminalReward I J t ψ e

theorem crossingReward_nonneg (I J : α → ℝ) (t : ℝ) (hb : BddAbove (range ψ))
    {e : α} (he : e ∈ S) : 0 ≤ crossingReward I J t ψ S e := by
  unfold crossingReward terminalReward
  apply sub_nonneg.mpr
  split
  next hj => exact le_levelReward hb he hj
  next => exact levelReward_nonneg _ _ _ _ hb

theorem levelReward_end (hm : Monotone ψ) (hn : ∀ v, 0 ≤ ψ v) (hb : BddAbove (range ψ))
    {e : α} (he : e ∈ S) (hi : ∀ r ∈ S, I r ≤ I e) (hj : J e < t) :
    levelReward I J t ψ S = ψ (I e) :=
  le_antisymm (levelReward_le (hn _) fun r hr _ => hm (hi r hr)) (le_levelReward hb he hj)

theorem crossingReward_union (hm : Monotone ψ) (hn : ∀ v, 0 ≤ ψ v)
    (hb : BddAbove (range ψ)) {m : α} (hs : m ∈ S) (ht : m ∈ T)
    (hi : ∀ r ∈ S, I r ≤ I m) (hj : ∀ r ∈ T, J m ≤ J r) (t : ℝ) (e : α) :
    crossingReward I J t ψ (S ∪ T) e =
      crossingReward I J t ψ S m + crossingReward I J t ψ T e := by
  unfold crossingReward terminalReward
  rw [levelReward_union _ _ _ _ _ hb]
  by_cases h : J m < t
  · rw [ite_eq_left h, levelReward_end hm hn hb hs hi h, max_eq_right (le_levelReward hb ht h)]
    ring
  · have hz : levelReward I J t ψ T = 0 := by
      refine le_antisymm (levelReward_le le_rfl ?_) (levelReward_nonneg _ _ _ _ hb)
      exact fun r hr hg => (h ((hj r hr).trans_lt hg)).elim
    rw [ite_eq_right h, hz, max_eq_left (levelReward_nonneg _ _ _ _ hb)]
    ring

theorem crossingReward_eq_zero (hm : Monotone ψ) (hn : ∀ v, 0 ≤ ψ v)
    (hb : BddAbove (range ψ)) {e : α} (he : e ∈ S)
    (hi : ∀ r ∈ S, I r ≤ I e) (hj : ∀ r ∈ S, J e ≤ J r) (t : ℝ) :
    crossingReward I J t ψ S e = 0 := by
  unfold crossingReward terminalReward
  by_cases h : J e < t
  · rw [ite_eq_left h, levelReward_end hm hn hb he hi h, sub_self]
  · rw [ite_eq_right h, sub_zero]
    refine le_antisymm (levelReward_le le_rfl ?_) (levelReward_nonneg _ _ _ _ hb)
    exact fun r hr hg => (h ((hj r hr).trans_lt hg)).elim

theorem crossingReward_image {β : Type*} (I J : β → ℝ) (t : ℝ) (ψ : ℝ → ℝ)
    (f : α → β) (S : Set α) (e : α) :
    crossingReward I J t ψ (f '' S) (f e) = crossingReward (I ∘ f) (J ∘ f) t ψ S e := by
  have h : (ψ ∘ I) '' {r | r ∈ f '' S ∧ J r < t} =
      (ψ ∘ (I ∘ f)) '' {r | r ∈ S ∧ (J ∘ f) r < t} := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨r,hr,rfl⟩,hj⟩,rfl⟩
      exact ⟨r,⟨hr,hj⟩,rfl⟩
    · rintro ⟨r,⟨hr,hj⟩,rfl⟩
      exact ⟨_,⟨⟨r,hr,rfl⟩,hj⟩,rfl⟩
  unfold crossingReward levelReward
  rw [h]
  rfl

/-- The two terminal terms are exchanged by swapping the weights. -/
theorem OrderedOutputs.crossing_comparison {F G : ℝ × ℝ → ℝ}
    (h : OrderedOutputs F G) (hm : Monotone ψ) (hb : BddAbove (range ψ))
    (t a b : ℝ) {w u : ℝ} (hw : w ∈ Icc (1 : ℝ) 2) (hu : u ∈ Icc (1 : ℝ) 2) :
    crossingReward F G t ψ (rising a b w u) (b+u,b+u+w) +
      crossingReward F G t ψ (rising a b u w) (b+w,b+w+u) ≤
    crossingReward F G t ψ (elbow a b w u) (b+w,b+w+u) +
      crossingReward F G t ψ (elbow a b u w) (b+u,b+u+w) := by
  unfold crossingReward
  linarith only [h.curve_comparison hm hb t a b hw hu]

end LPP.Stationary
