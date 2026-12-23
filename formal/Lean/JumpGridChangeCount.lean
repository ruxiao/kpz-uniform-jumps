import Mathlib.Tactic

noncomputable section
open Classical
namespace KpzJumpAudit

/-- On a finite ordered grid with monotone values, the number of strict
adjacent changes is exactly the number of distinct values minus one. -/
theorem grid_change_count {α : Type*} [LinearOrder α] (f : ℕ→α)
    (hf : Monotone f) (n : ℕ) :
    ((Finset.range (n+1)).image f).card =
    ((Finset.range n).filter (fun j=>f j≠ f (j+1))).card+1 := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.range_add_one (n:=n+1),Finset.image_insert]
    conv_rhs => rw [Finset.range_add_one (n:=n)]
    by_cases h : f n=f (n+1)
    · have hm : f (n+1)∈(Finset.range (n+1)).image f :=
        Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),h⟩
      rw [Finset.insert_eq_of_mem hm,Finset.filter_insert]
      simp [h,ih]
    · have hm : f (n+1)∉(Finset.range (n+1)).image f := by
        intro hh
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
        have hle : j≤ n := by have := Finset.mem_range.mp hj;omega
        exact h (le_antisymm (hf (Nat.le_succ n)) (he ▸ hf hle))
      rw [Finset.card_insert_of_notMem hm,Finset.filter_insert]
      rw [if_pos h]
      rw [Finset.card_insert_of_notMem]
      · omega
      · simp

#print axioms grid_change_count
end KpzJumpAudit
