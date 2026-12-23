module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Comparison at a fixed output level, pp. 32–33

Replace the area integral by a comparison on each horizontal level t of Qj.
The reward is a bounded increasing function of Qi, evaluated while Qj < t.
The weights w and u enter symmetrically. The two graphs can be compared
to the two horizontal-then-vertical curves before taking any expectations.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Stationary

/-- Outputs ordered as (Qi,Qj), with i < j in the unreversed coordinates.
Raising x increases Qi. If it strictly increases Qj, the new optimizer for
Qj starts at the x site. Crossing then protects Qi even if z is decreased. -/
structure OrderedOutputs (I J : ℝ × ℝ → ℝ) : Prop where
  left : ∀ z : ℝ, Monotone fun x => I (x,z)
  right : ∀ x : ℝ, Monotone fun z => J (x,z)
  horizontal : ∀ z : ℝ, Continuous fun x => J (x,z)
  cross : ∀ {x y v z : ℝ}, x ≤ y → v ≤ z → J (x,z) < J (y,z) → I (x,z) ≤ I (y,v)

/-- Curve with its appended vertical segment. -/
def elbow (a b w u : ℝ) : Set (ℝ × ℝ) :=
  (Icc a (b+w) ×ˢ {b+w}) ∪ ({b+w} ×ˢ Icc (b+w) (b+w+u))

/-- Curve with its prepended segment. Here b = max(a,H). -/
def rising (a b w u : ℝ) : Set (ℝ × ℝ) :=
  {r | r.1 ∈ Icc a (b+u) ∧ r.2 = max b r.1 + w}

def levelReward {α : Type*} (I J : α → ℝ) (t : ℝ) (ψ : ℝ → ℝ) (S : Set α) : ℝ :=
  sSup (insert 0 ((ψ ∘ I) '' {r | r ∈ S ∧ J r < t}))

variable {α : Type*} {I J : α → ℝ} {ψ : ℝ → ℝ} {t : ℝ} {S T : Set α}

theorem levelReward_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r ∈ S, J r < t → ψ (I r) ≤ c) : levelReward I J t ψ S ≤ c := by
  apply csSup_le (insert_nonempty ..)
  rintro _ (rfl | ⟨r, ⟨hr,hj⟩, rfl⟩)
  · exact hc
  · exact h r hr hj

private theorem reward_bdd (I J : α → ℝ) (S : Set α) (t : ℝ) (hb : BddAbove (range ψ)) :
    BddAbove (insert 0 ((ψ ∘ I) '' {r | r ∈ S ∧ J r < t})) := by
  obtain ⟨c,hc⟩ := hb
  refine ⟨max 0 c, ?_⟩
  rintro _ (rfl | ⟨r, -, rfl⟩)
  · exact le_max_left _ _
  · exact (hc (mem_range_self (I r))).trans (le_max_right _ _)

theorem levelReward_nonneg (I J : α → ℝ) (t : ℝ) (S : Set α) (hb : BddAbove (range ψ)) :
    0 ≤ levelReward I J t ψ S :=
  le_csSup (reward_bdd I J S t hb) (mem_insert _ _)

theorem le_levelReward (hb : BddAbove (range ψ)) {r : α} (hr : r ∈ S) (hj : J r < t) :
    ψ (I r) ≤ levelReward I J t ψ S :=
  le_csSup (reward_bdd I J S t hb) (Or.inr ⟨r,⟨hr,hj⟩,rfl⟩)

theorem levelReward_union (I J : α → ℝ) (t : ℝ) (S T : Set α) (hb : BddAbove (range ψ)) :
    levelReward I J t ψ (S ∪ T) = max (levelReward I J t ψ S) (levelReward I J t ψ T) := by
  apply le_antisymm
  · refine levelReward_le ((levelReward_nonneg I J t S hb).trans (le_max_left _ _)) ?_
    rintro r (hr | hr) hj
    · exact (le_levelReward hb hr hj).trans (le_max_left _ _)
    · exact (le_levelReward hb hr hj).trans (le_max_right _ _)
  · apply max_le
    · exact levelReward_le (levelReward_nonneg _ _ _ _ hb) fun _ hr hj =>
        le_levelReward hb (Or.inl hr) hj
    · exact levelReward_le (levelReward_nonneg _ _ _ _ hb) fun _ hr hj =>
        le_levelReward hb (Or.inr hr) hj

section Plane

variable {F G : ℝ × ℝ → ℝ} {a b w u x z : ℝ}

/-- If a point is northwest of the corner, a point of the elbow has at
least the same reward. Strict feasibility permits a direct IVT argument. -/
theorem OrderedOutputs.elbow_leader (h : OrderedOutputs F G)
    (hx : x ∈ Icc a (b+w)) (hz : z ∈ Icc (b+w) (b+w+u)) (hg : G (x,z) < t) :
    ∃ r ∈ elbow a b w u, G r < t ∧ F (x,z) ≤ F r := by
  by_cases he : G (b+w,z) < t
  · exact ⟨(b+w,z), Or.inr ⟨rfl,hz⟩, he, h.left z hx.2⟩
  obtain ⟨v,hv,ht⟩ := exists_between hg
  obtain ⟨y,hy,hyv⟩ := intermediate_value_Icc hx.2 (h.horizontal z).continuousOn
    (show v ∈ Icc (G (x,z)) (G (b+w,z)) from ⟨hv.le,ht.le.trans (not_lt.mp he)⟩)
  change G (y,z) = v at hyv
  refine ⟨(y,b+w), Or.inl ⟨⟨hx.1.trans hy.1, hy.2⟩,rfl⟩, ?_, ?_⟩
  · exact (h.right y hz.1).trans_lt (hyv.trans_lt ht)
  · exact h.cross hy.1 hz.1 (hv.trans_eq hyv.symm)

private theorem smaller_graph (h : OrderedOutputs F G) (hm : Monotone ψ)
    (hb : BddAbove (range ψ)) (t a b : ℝ) (hw : 1 ≤ w) (hwu : w ≤ u) (hu : u ≤ 2) :
    levelReward F G t ψ (rising a b w u) ≤
      max (levelReward F G t ψ (elbow a b w u)) (levelReward F G t ψ (elbow a b u w)) := by
  refine levelReward_le ((levelReward_nonneg _ _ _ _ hb).trans (le_max_left _ _)) ?_
  rintro ⟨x,z⟩ ⟨⟨ha,hx⟩,hz⟩ hg
  change z = max b x + w at hz
  change a ≤ x at ha
  change x ≤ b+u at hx
  have hv : max b x ≤ b + u := max_le (by linarith) hx
  by_cases he : x ≤ b + w
  · have ht : z ∈ Icc (b+w) (b+w+u) :=
      ⟨by linarith [le_max_left b x], by linarith⟩
    obtain ⟨r,hr,hg',hf⟩ := h.elbow_leader ⟨ha,he⟩ ht hg
    exact ((hm hf).trans (le_levelReward hb hr hg')).trans (le_max_left _ _)
  · have ht : z ∈ Icc (b+u) (b+u+w) :=
      ⟨by linarith [le_max_right b x], by linarith⟩
    obtain ⟨r,hr,hg',hf⟩ := h.elbow_leader ⟨ha,hx⟩ ht hg
    exact ((hm hf).trans (le_levelReward hb hr hg')).trans (le_max_right _ _)

private theorem larger_graph (h : OrderedOutputs F G) (hm : Monotone ψ)
    (hb : BddAbove (range ψ)) (t a b : ℝ) (hw : 1 ≤ w) (hwu : w ≤ u) :
    levelReward F G t ψ (rising a b u w) ≤
      min (levelReward F G t ψ (elbow a b w u)) (levelReward F G t ψ (elbow a b u w)) := by
  refine levelReward_le (le_min (levelReward_nonneg _ _ _ _ hb)
    (levelReward_nonneg _ _ _ _ hb)) ?_
  rintro ⟨x,z⟩ ⟨⟨ha,hx⟩,hz⟩ hg
  change z = max b x + u at hz
  change a ≤ x at ha
  change x ≤ b+w at hx
  have hv : max b x ≤ b + w := max_le (by linarith) hx
  have hl := le_max_left b x
  apply le_min
  · have ht : z ∈ Icc (b+w) (b+w+u) := ⟨by linarith, by linarith⟩
    obtain ⟨r,hr,hg',hf⟩ := h.elbow_leader ⟨ha,hx⟩ ht hg
    exact (hm hf).trans (le_levelReward hb hr hg')
  · have ht : z ∈ Icc (b+u) (b+u+w) := ⟨by linarith, by linarith⟩
    obtain ⟨r,hr,hg',hf⟩ := h.elbow_leader ⟨ha,by linarith⟩ ht hg
    exact (hm hf).trans (le_levelReward hb hr hg')

/-- The paired graph and elbow have the same endpoint pairs. Summing
over the transposition of two weights removes the terminal contribution. -/
theorem OrderedOutputs.curve_comparison (h : OrderedOutputs F G) (hm : Monotone ψ)
    (hb : BddAbove (range ψ)) (t a b : ℝ) (hw : w ∈ Icc (1 : ℝ) 2)
    (hu : u ∈ Icc (1 : ℝ) 2) :
    levelReward F G t ψ (rising a b w u) + levelReward F G t ψ (rising a b u w) ≤
      levelReward F G t ψ (elbow a b w u) + levelReward F G t ψ (elbow a b u w) := by
  rcases le_total w u with hwu | huw
  · exact (add_le_add (smaller_graph h hm hb t a b hw.1 hwu hu.2)
      (larger_graph h hm hb t a b hw.1 hwu)).trans_eq (max_add_min _ _)
  · exact (add_le_add (larger_graph h hm hb t a b hu.1 huw)
      (smaller_graph h hm hb t a b hu.1 huw hw.2)).trans_eq
        ((min_add_max _ _).trans (add_comm _ _))

end Plane

end LPP.Stationary
