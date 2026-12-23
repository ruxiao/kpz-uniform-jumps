import JumpAncestorIntegerStationary
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def integerAncestorCount (b d : ℝ) (n : ℕ) (x : ℤ) (w : ℕ) (s : AncState) : ℕ :=
  ((Finset.range (w+1)).image fun (j : ℕ)=>stateAncestor b d n s (x+j)).card

theorem integerAncestorCount_shift (b d : ℝ) (n w : ℕ) (x : ℤ) (s : AncState) :
    integerAncestorCount b d n 0 w (inputShift x s.1,noiseShift x s.2)=
      integerAncestorCount b d n x w s := by
  unfold integerAncestorCount
  let f := fun j : ℕ=>stateAncestor b d n (inputShift x s.1,noiseShift x s.2) (0+j)
  let g := fun j : ℕ=>stateAncestor b d n s (x+j)
  have he : ((Finset.range (w+1)).image f).image (fun y : ℤ=>y+x)=
      (Finset.range (w+1)).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j hj
    have H := stateAncestor_shift b d n s x (j:ℤ)
    simpa [f,g,add_comm] using H
  rw [←he,Finset.card_image_of_injective _ (by intro a c h;change a+x=c+x at h;omega : Function.Injective fun y : ℤ=>y+x)]

theorem monotone_image_count_int (a : ℕ→ℤ) (ha : Monotone a) (w : ℕ) :
    ((Finset.range (w+1)).image a).card=
      1+∑ k∈Finset.range w,if a k≠a (k+1) then 1 else 0 := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hR : Finset.range (w+1+1)=insert (w+1) (Finset.range (w+1)) := by
      ext k
      simp only [Finset.mem_range,Finset.mem_insert]
      omega
    rw [hR,Finset.image_insert,Finset.sum_range_succ]
    by_cases he : a w=a (w+1)
    · have hm : a (w+1)∈(Finset.range (w+1)).image a :=
        Finset.mem_image.mpr ⟨w,Finset.mem_range.mpr (by omega),he⟩
      rw [Finset.insert_eq_of_mem hm,if_neg (not_not.mpr he),ih]
      omega
    · have hm : a (w+1)∉(Finset.range (w+1)).image a := by
        rintro h
        obtain ⟨k,hk,hek⟩ := Finset.mem_image.mp h
        have hk' : k≤w := by have := Finset.mem_range.mp hk;omega
        have H := ha hk'
        have H' := ha (show w≤w+1 by omega)
        exact he (le_antisymm H' (hek ▸ H))
      rw [Finset.card_insert_of_notMem hm,if_pos he,ih]
      omega

theorem integerAncestorCount_measurable (b d : ℝ) (n w : ℕ) :
    Measurable (integerAncestorCount b d n 0 w) := by
  have hEq : integerAncestorCount b d n 0 w =
      (fun s=>1+∑ j∈Finset.range w,if stateAncestor b d n s j≠stateAncestor b d n s ((j:ℤ)+1) then 1 else 0) := by
    funext s
    unfold integerAncestorCount
    simp only [zero_add]
    exact monotone_image_count_int _ (fun x y h=>intAncestor_monotone s.1 (fun t y=>s.2 (t,y)) b d n (show (x:ℤ)≤y by exact_mod_cast h)) w
  rw [hEq]
  apply Measurable.const_add
  apply Finset.measurable_sum
  intro j hj
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_eq_fun (stateAncestor_measurable b d n j)
    (stateAncestor_measurable b d n ((j:ℤ)+1))).compl

#print axioms integerAncestorCount_shift
#print axioms integerAncestorCount_measurable
end KpzJumpAudit.FiniteLPP
