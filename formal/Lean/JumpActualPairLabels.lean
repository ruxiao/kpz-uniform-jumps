import JumpBirthLabelIntervals
import JumpActualBirthCopy
import JumpAncestorIntegerMeasurable

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

def pairBirth (F G : ℤ→Row) (t x : ℤ) : Prop :=
  rowParent (F (t-1)) x≠rowParent (G (t-1)) x

def pairLabel (F G : ℤ→Row) (base : ℤ) (n : ℕ) (x : ℤ) : ℕ×ℤ :=
  birthLabel (fun j x=>pairBirth F G (base+j) x)
    (fun j x=>rowParent (F (base+j-1)) x) n x

theorem pairLabel_succ (F G : ℤ→Row) (base : ℤ) (n : ℕ) (x : ℤ) :
    pairLabel F G base (n+1) x=
      if pairBirth F G (base+(n+1:ℕ)) x then (n+1,x)
      else pairLabel F G base n (rowParent (F (base+n)) x) := by
  unfold pairLabel
  rw [birthLabel]
  have he : base+((n+1:ℕ):ℤ)-1=base+(n:ℤ) := by push_cast;ring
  rw [he]

theorem pairLabel_bounds (F G : ℤ→Row) (base : ℤ) (n : ℕ) (x : ℤ) :
    (pairLabel F G base n x).1≤n ∧
      (pairLabel F G base n x).2≤x ∧ x≤(pairLabel F G base n x).2+n := by
  unfold pairLabel
  refine ⟨birthLabel_layer_le _ _ _ _,birthLabel_position _ _ ?_ n x⟩
  intro j y
  unfold rowParent
  split <;> omega

theorem rowParent_measurable_family {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω→ℤ→Row) (hm : ∀ t x,Measurable fun s=>F s t x) (t x : ℤ) :
    Measurable (fun s=>rowParent (F s t) x) :=
  Measurable.ite (measurableSet_lt (hm t (x-1)) (hm t x)) measurable_const measurable_const

theorem pairLabel_measurable {Ω : Type*} [MeasurableSpace Ω] (F G : Ω→ℤ→Row)
    (hF : ∀ t x,Measurable fun s=>F s t x) (hG : ∀ t x,Measurable fun s=>G s t x)
    (base : ℤ) (n : ℕ) (x : ℤ) :
    Measurable (fun s=>pairLabel (F s) (G s) base n x) := by
  induction n generalizing x with
  | zero=>exact measurable_const
  | succ n ih=>
    simp only [pairLabel_succ]
    apply Measurable.ite
    · exact (measurableSet_eq_fun (rowParent_measurable_family F hF _ _) (rowParent_measurable_family G hG _ _)).compl
    · exact measurable_const
    · exact measurable_int_select _ ih _ (rowParent_measurable_family F hF _ _)

theorem pairLabel_interval_increment (F G : ℤ→Row)
    (hmono : ∀ t, Monotone (fun x=>G t x-F t x))
    (hstep : ∀ t x, (rowParent (F (t-1)) x=rowParent (G (t-1)) x ∧
      G t x-F t x=G (t-1) (rowParent (F (t-1)) x)-F (t-1) (rowParent (F (t-1)) x)) ∨
      (rowParent (F (t-1)) x=x-1 ∧ rowParent (G (t-1)) x=x ∧
      G (t-1) (x-1)-F (t-1) (x-1)<G t x-F t x ∧ G t x-F t x<G (t-1) x-F (t-1) x))
    (base : ℤ) (n : ℕ) :
    (∀ x y z : ℤ,x≤y→y≤z→pairLabel F G base n x=pairLabel F G base n z→
      pairLabel F G base n x=pairLabel F G base n y) ∧
    (∀ x : ℤ, (pairLabel F G base n (x-1)≠pairLabel F G base n x ∧
      0<(pairLabel F G base n x).1→G (base+n) (x-1)-F (base+n) (x-1)<G (base+n) x-F (base+n) x) ∧
      (G (base+n) (x-1)-F (base+n) (x-1)<G (base+n) x-F (base+n) x→
      pairLabel F G base n (x-1)≠pairLabel F G base n x)) := by
  let B := fun j : ℕ=>pairBirth F G (base+j)
  let P := fun (j : ℕ) x=>rowParent (F (base+j-1)) x
  let Z := fun (j : ℕ) x=>G (base+j) x-F (base+j) x
  have hZ : ∀ j,Monotone (Z j) := fun j=>hmono _
  have hP : ∀ j,Monotone (P (j+1)) := fun j=>rowParent_mono _
  have hc : ∀ j x, ¬ B (j+1) x→Z (j+1) x=Z j (P (j+1) x) := by
    intro j x h
    have he : base+((j+1:ℕ):ℤ)-1=base+(j:ℤ) := by push_cast;ring
    rcases hstep (base+(j+1:ℕ)) x with H|H
    · simpa only [Z,P,he] using H.2
    · exact False.elim (h (by unfold B pairBirth;rw [H.1,H.2.1];omega))
  have hb : ∀ j x,B (j+1) x→Z j (x-1)<Z (j+1) x ∧ Z (j+1) x<Z j x := by
    intro j x h
    have he : base+((j+1:ℕ):ℤ)-1=base+(j:ℤ) := by push_cast;ring
    rcases hstep (base+(j+1:ℕ)) x with H|H
    · exact False.elim (h H.1)
    · simpa only [Z,he] using H.2.2
  exact ⟨birthLabel_interval B P Z hZ hP hc hb n,birthLabel_increment_sandwich B P Z hZ hc hb n⟩

#print axioms pairLabel_measurable
#print axioms pairLabel_interval_increment
end KpzJumpAudit
