module

public import LPP.Stationary.CrossingReward
public import LPP.Stationary.Ordered
import Mathlib.Tactic.Linarith

/-! # Cutting the two paths into the segments of p. 32 -/

@[expose] public section
noncomputable section
open Set

namespace LPP.Stationary

theorem TwoSites.monotone_output {h : ℝ × ℝ → ℤ → ℝ} {r i : ℤ}
    {ω : Environment} {s : ℕ} {F : ℝ × ℝ → ℝ}
    (hc : TwoSites h r) (hf : ∀ a, IsOutput ω (h a) s i (F a)) : Monotone F := by
  rintro ⟨x,z⟩ ⟨y,v⟩ hv
  exact (hf _).mono (hf _) fun k _ =>
    (hc.x_mono hv.1 z k).trans (hc.mono y k hv.2)

namespace Segments

def along (I J : ℝ × ℝ → ℝ) (t : ℝ) (ψ : ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ) :=
  crossingReward (I ∘ γ) (J ∘ γ) t ψ (Icc a b) b

def flat (z x : ℝ) := (x,z)
def up (x z : ℝ) := (x,z)
def graph (b w x : ℝ) := (x,max b x + w)

variable {I J : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {a b w u : ℝ}

theorem along_add (hi : Monotone I) (hj : Monotone J) (hm : Monotone ψ)
    (hn : ∀ v, 0 ≤ ψ v) (hb : BddAbove (range ψ)) {γ : ℝ → ℝ × ℝ}
    (hg : Monotone γ) (t : ℝ) {m : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    along I J t ψ γ a b = along I J t ψ γ a m + along I J t ψ γ m b := by
  unfold along
  rw [← Icc_union_Icc_eq_Icc ham hmb]
  exact crossingReward_union hm hn hb (right_mem_Icc.mpr ham) (left_mem_Icc.mpr hmb)
    (fun r hr => hi (hg hr.2)) (fun r hr => hj (hg hr.1)) _ _

theorem split_graph (hi : Monotone I) (hj : Monotone J) (hm : Monotone ψ)
    (hn : ∀ v, 0 ≤ ψ v) (hb : BddAbove (range ψ))
    (t : ℝ) (hab : a ≤ b) (hu : 0 ≤ u) (w : ℝ) :
    crossingReward I J t ψ (rising a b w u) (b+u,b+u+w) =
      along I J t ψ (graph b w) a (a+u) + along I J t ψ (graph b w) (a+u) (b+u) := by
  have he : rising a b w u = graph b w '' Icc a (b+u) := by
    ext ⟨x,z⟩
    simp [rising, graph, eq_comm]
  have ht : (b+u,b+u+w) = graph b w (b+u) := by
    simp [graph, max_eq_right (le_add_of_nonneg_right hu)]
  have hg : Monotone (graph b w) := fun x y h =>
    ⟨h, add_le_add (max_le_max le_rfl h) le_rfl⟩
  rw [he, ht, crossingReward_image]
  exact along_add hi hj hm hn hb hg t (le_add_of_nonneg_right hu) (add_le_add hab le_rfl)

theorem split_elbow (hi : Monotone I) (hj : Monotone J) (hm : Monotone ψ)
    (hn : ∀ v, 0 ≤ ψ v) (hb : BddAbove (range ψ))
    (t : ℝ) (hab : a ≤ b) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    crossingReward I J t ψ (elbow a b w u) (b+w,b+w+u) =
      along I J t ψ (flat (b+w)) a (b+w) + along I J t ψ (up (b+w)) (b+w) (b+w+u) := by
  have he : elbow a b w u =
      (flat (b+w) '' Icc a (b+w)) ∪ (up (b+w) '' Icc (b+w) (b+w+u)) := by
    ext ⟨x,z⟩
    simp [elbow, flat, up, eq_comm, and_comm]
  have hx := hab.trans (le_add_of_nonneg_right hw)
  have hz := le_add_of_nonneg_right (a := b+w) hu
  rw [he, crossingReward_union hm hn hb
    (show (b+w,b+w) ∈ flat (b+w) '' Icc a (b+w) from ⟨_, right_mem_Icc.mpr hx, rfl⟩)
    (show (b+w,b+w) ∈ up (b+w) '' Icc (b+w) (b+w+u) from ⟨_, left_mem_Icc.mpr hz, rfl⟩)
    (I := I) (J := J)]
  · exact congrArg₂ (· + ·) (crossingReward_image I J t ψ (flat (b+w)) (Icc a (b+w)) (b+w))
      (crossingReward_image I J t ψ (up (b+w)) (Icc (b+w) (b+w+u)) (b+w+u))
  · rintro _ ⟨x,hx',rfl⟩
    exact hi ⟨hx'.2,le_rfl⟩
  · rintro _ ⟨z,hz',rfl⟩
    exact hj ⟨le_rfl,hz'.1⟩

/-- Difference of the original and newly updated segments at one level,
including the two terms which cancel with the neighboring segments. -/
def balance (I J : ℝ × ℝ → ℝ) (t : ℝ) (ψ : ℝ → ℝ) (a b w u : ℝ) :=
  along I J t ψ (graph b w) a (a+u) + along I J t ψ (graph b w) (a+u) (b+u)
  - along I J t ψ (flat (b+w)) a (b+w) - along I J t ψ (up (b+w)) (b+w) (b+w+u)

theorem balance_pair (ho : OrderedOutputs I J) (hi : Monotone I) (hj : Monotone J)
    (hm : Monotone ψ) (hn : ∀ v, 0 ≤ ψ v) (hb : BddAbove (range ψ))
    (t : ℝ) (hab : a ≤ b) (hw : w ∈ Icc (1 : ℝ) 2) (hu : u ∈ Icc (1 : ℝ) 2) :
    balance I J t ψ a b w u + balance I J t ψ a b u w ≤ 0 := by
  have hw' := zero_le_one.trans hw.1
  have hu' := zero_le_one.trans hu.1
  have h := ho.crossing_comparison hm hb t a b hw hu
  rw [split_graph hi hj hm hn hb t hab hu', split_graph hi hj hm hn hb t hab hw',
    split_elbow hi hj hm hn hb t hab hw' hu', split_elbow hi hj hm hn hb t hab hu' hw'] at h
  unfold balance
  linarith only [h]

end Segments

end LPP.Stationary
