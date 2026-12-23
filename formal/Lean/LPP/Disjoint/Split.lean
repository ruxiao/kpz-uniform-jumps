module

public import LPP.Disjoint.Swap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

/-! # Splitting a shared coordinate, pp. 42–43

In each pair of increasing events at least one ignores the coordinate
being split. Comparing both orders of the sampled values proves the
inequality for totally ordered weights, including ties.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Disjoint

variable {ι α κ : Type*} [DecidableEq ι]

def Ignores (A : Set (ι → α)) (i : ι) : Prop :=
  ∀ x ∈ A, ∀ y, (∀ j, j ≠ i → x j = y j) → y ∈ A

def Occurs (E F : κ → Set (ι → α)) (x y : ι → α) : Prop :=
  ∃ k, x ∈ E k ∧ y ∈ F k

open Classical in
def bit (P : Prop) : ℝ := if P then 1 else 0

private theorem compare_bits {P Q R T : Prop} (h : P → R ∧ T) (g : Q → R ∨ T) :
    bit P + bit Q ≤ bit R + bit T := by
  unfold bit
  split_ifs <;> norm_num <;> tauto

variable [LinearOrder α] {E F : κ → Set (ι → α)} {i : ι}

omit [DecidableEq ι] in
theorem compare_orders (he : ∀ k, IsUpperSet (E k)) (hf : ∀ k, IsUpperSet (F k))
    (h : ∀ k, Ignores (E k) i ∨ Ignores (F k) i)
    {x X y Y : ι → α} (hx : x ≤ X) (hy : y ≤ Y)
    (hx' : ∀ j, j ≠ i → X j = x j) (hy' : ∀ j, j ≠ i → Y j = y j) :
    bit (Occurs E F x y) + bit (Occurs E F X Y) ≤
      bit (Occurs E F x Y) + bit (Occurs E F X y) := by
  apply compare_bits
  · rintro ⟨k,hk,hl⟩
    exact ⟨⟨k,hk,hf k hy hl⟩,⟨k,he k hx hk,hl⟩⟩
  · rintro ⟨k,hk,hl⟩
    rcases h k with h₁ | h₂
    · exact Or.inl ⟨k,h₁ X hk x hx',hl⟩
    · exact Or.inr ⟨k,hk,h₂ Y hl y hy'⟩

def mix (S : Finset ι) (z : (ι → α) × (ι → α)) (k : ι) :=
  if k ∈ S then z.2 k else z.1 k

def splitEvent (E F : κ → Set (ι → α)) (S : Finset ι) : Set ((ι → α) × (ι → α)) :=
  {z | Occurs E F z.1 (mix S z)}

theorem split_bits (he : ∀ k, IsUpperSet (E k)) (hf : ∀ k, IsUpperSet (F k))
    (h : ∀ k, Ignores (E k) i ∨ Ignores (F k) i)
    {S : Finset ι} (hi : i ∉ S) (z : (ι → α) × (ι → α)) :
    bit (z ∈ splitEvent E F S) + bit (swapAt i z ∈ splitEvent E F S) ≤
    bit (z ∈ splitEvent E F (insert i S)) + bit (swapAt i z ∈ splitEvent E F (insert i S)) := by
  have hx (j : ι) (hj : j ≠ i) : (swapAt i z).1 j = z.1 j := swapAt_fst_of_ne hj _
  have hy (j : ι) (hj : j ≠ i) : mix S (swapAt i z) j = mix S z j := by
    simp only [mix, hx j hj, swapAt_snd_of_ne hj]
  have ha : mix (insert i S) z = mix S (swapAt i z) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [mix,hi]
    · rw [hy j hj]; simp [mix,hj]
  have hb : mix (insert i S) (swapAt i z) = mix S z := by
    funext j
    by_cases hj : j = i
    · subst j; simp [mix,hi]
    · simp [mix,hj, hx j hj, swapAt_snd_of_ne hj]
  simp only [splitEvent,mem_ofPred_eq,ha,hb]
  rcases le_total (z.1 i) (z.2 i) with hle | hle
  · have h1 : z.1 ≤ (swapAt i z).1 := by
      intro j; by_cases hj : j = i
      · subst j; simpa using hle
      · exact (hx j hj).ge
    have h2 : mix S z ≤ mix S (swapAt i z) := by
      intro j; by_cases hj : j = i
      · subst j; simp [mix,hi,hle]
      · exact (hy j hj).ge
    exact compare_orders he hf h h1 h2 hx hy
  · have h1 : (swapAt i z).1 ≤ z.1 := by
      intro j; by_cases hj : j = i
      · subst j; simpa using hle
      · exact (hx j hj).le
    have h2 : mix S (swapAt i z) ≤ mix S z := by
      intro j; by_cases hj : j = i
      · subst j; simp [mix,hi,hle]
      · exact (hy j hj).le
    rw [add_comm, add_comm (bit (Occurs E F z.1 (mix S (swapAt i z))))]
    exact compare_orders he hf h h1 h2 (fun j hj => (hx j hj).symm)
      (fun j hj => (hy j hj).symm)

end LPP.Disjoint
