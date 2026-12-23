import JumpAncestorIntegerCountBasic
import JumpAncestorActualRestriction
import JumpAncestorCountMeasurable

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem finite_integer_ancestor_count (N n x w : ℕ) (s : AncState) (b d q : ℝ)
    (hn : n≤x) (hx : x+w≤N) :
    ancestorCount (fun y=>s.1 y-q) (restrictNoise N s.2) b d n x w =
      integerAncestorCount b d n x w s := by
  unfold ancestorCount integerAncestorCount
  let f := fun j : ℕ=>winnerOrigin (fun y=>s.1 y-q) (restrictNoise N s.2) b d n (x+j)
  let g := fun j : ℕ=>stateAncestor b d n s (x+j)
  have he : ((Finset.range (w+1)).image f).image (fun y : ℕ=>(y:ℤ))=
      (Finset.range (w+1)).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h := actual_winner_restriction N n (x+j) s b d q (by omega) (by omega)
    simpa [f,g] using h
  rw [←he,Finset.card_image_of_injective _ (Nat.cast_injective (R:=ℤ))]

#print axioms finite_integer_ancestor_count
end KpzJumpAudit.FiniteLPP
