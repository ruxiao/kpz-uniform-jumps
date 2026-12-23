import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

noncomputable section
open Classical
namespace KpzJumpAudit

/-- Labels of a birth/copy evolution, with layer 0 an unmarked initial
label. Later labels record the latest birth encountered backwards. -/
def birthLabel (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) : ℕ→ℤ→ℕ×ℤ
  | 0,x => (0,x)
  | n+1,x => if B (n+1) x then (n+1,x) else birthLabel B P n (P (n+1) x)

theorem birthLabel_layer_le (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) (n : ℕ) (x : ℤ) :
    (birthLabel B P n x).1≤n := by
  induction n generalizing x with
  | zero => simp [birthLabel]
  | succ n ih =>
    unfold birthLabel
    split
    · exact le_rfl
    · exact (ih _).trans (Nat.le_succ n)

theorem birthLabel_value (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) (Z : ℕ→ℤ→ℝ)
    (hcopy : ∀ n x, ¬B (n+1) x → Z (n+1) x=Z n (P (n+1) x))
    (n : ℕ) (x : ℤ) : Z n x=Z (birthLabel B P n x).1 (birthLabel B P n x).2 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    unfold birthLabel
    split
    · rfl
    · rename_i h
      exact (hcopy n x h).trans (ih _)

theorem birthLabel_birth (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) (n : ℕ) (x : ℤ)
    (h : 0<(birthLabel B P n x).1) :
    B (birthLabel B P n x).1 (birthLabel B P n x).2 := by
  induction n generalizing x with
  | zero => simp [birthLabel] at h
  | succ n ih =>
    by_cases hb : B (n+1) x
    · simpa [birthLabel,hb] using hb
    · simp only [birthLabel,if_neg hb] at h ⊢
      exact ih _ h

theorem birthLabel_position (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ)
    (hP : ∀ n x, x-1≤P (n+1) x ∧ P (n+1) x≤x) (n : ℕ) (x : ℤ) :
    (birthLabel B P n x).2≤x ∧ x≤(birthLabel B P n x).2+(n:ℤ) := by
  induction n generalizing x with
  | zero => simp [birthLabel]
  | succ n ih =>
    unfold birthLabel
    split
    · push_cast; omega
    · have H := ih (P (n+1) x)
      have H' := hP n x
      push_cast
      omega

/-- A surviving older label has a representative at every intermediate
layer down to its creation. -/
theorem birthLabel_representative (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ)
    (n j : ℕ) (x : ℤ) (hj : (birthLabel B P n x).1≤j) (hjn : j≤n) :
    ∃ y,birthLabel B P j y=birthLabel B P n x := by
  induction n generalizing x j with
  | zero =>
    have : j=0 := by omega
    subst j
    exact ⟨x,rfl⟩
  | succ n ih =>
    by_cases h : j=n+1
    · subst j
      exact ⟨x,rfl⟩
    · have hjn' : j≤n := by omega
      by_cases hb : B (n+1) x
      · simp [birthLabel,hb] at hj;omega
      · simp only [birthLabel,if_neg hb] at hj ⊢
        exact ih j _ hj hjn'

/-- Distinct labels, one of which is a genuine birth, have distinct
values at any common later layer. No geodesic uniqueness is needed
for this implication: order and the strict birth interval suffice. -/
theorem birthLabel_distinct_value (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) (Z : ℕ→ℤ→ℝ)
    (hmono : ∀ n,Monotone (Z n))
    (hcopy : ∀ n x, ¬B (n+1) x → Z (n+1) x=Z n (P (n+1) x))
    (hbirth : ∀ n x,B (n+1) x → Z n (x-1)<Z (n+1) x ∧ Z (n+1) x<Z n x)
    (n : ℕ) (x y : ℤ) (hne : birthLabel B P n x≠birthLabel B P n y)
    (hpos : 0<(birthLabel B P n x).1 ∨ 0<(birthLabel B P n y).1) :
    Z n x≠Z n y := by
  intro he
  let L := birthLabel B P n x
  let M := birthLabel B P n y
  have hvalue : Z L.1 L.2=Z M.1 M.2 :=
    (birthLabel_value B P Z hcopy n x).symm.trans (he.trans (birthLabel_value B P Z hcopy n y))
  -- compare the newer label against the previous layer of its birth
  have distinguish (u v : ℤ) (h : (birthLabel B P n v).1≤(birthLabel B P n u).1)
      (hp : 0<(birthLabel B P n u).1)
      (hv : Z (birthLabel B P n u).1 (birthLabel B P n u).2 =
        Z (birthLabel B P n v).1 (birthLabel B P n v).2) :
      birthLabel B P n u=birthLabel B P n v := by
    let A := birthLabel B P n u
    let C := birthLabel B P n v
    have hb := birthLabel_birth B P n u hp
    change B A.1 A.2 at hb
    have ha : A.1-1+1=A.1 := by dsimp [A];omega
    have H := hbirth (A.1-1) A.2 (by rwa [ha])
    rw [ha] at H
    by_cases heq : A.1=C.1
    · have hcpos : 0<C.1 := by omega
      have hc := birthLabel_birth B P n v hcpos
      change B C.1 C.2 at hc
      have hc' : B A.1 C.2 := by rwa [heq]
      have H' := hbirth (A.1-1) C.2 (by rwa [ha])
      rw [ha] at H'
      have hpos' : A.2=C.2 := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt|hlt
        · have HH := hmono (A.1-1) (show A.2≤C.2-1 by omega)
          rw [←heq] at hv
          change Z A.1 A.2=Z A.1 C.2 at hv
          linarith
        · have HH := hmono (A.1-1) (show C.2≤A.2-1 by omega)
          rw [←heq] at hv
          change Z A.1 A.2=Z A.1 C.2 at hv
          linarith
      exact Prod.ext heq hpos'
    · have hC : C.1≤A.1-1 := by change C.1≤A.1 at h;omega
      have hAn := birthLabel_layer_le B P n u
      obtain ⟨w,hw⟩ := birthLabel_representative B P n (A.1-1) v hC (by change A.1≤n at hAn;omega)
      have hh := birthLabel_value B P Z hcopy (A.1-1) w
      rw [hw] at hh
      change Z (A.1-1) w=Z C.1 C.2 at hh
      change Z A.1 A.2=Z C.1 C.2 at hv
      exfalso
      by_cases hw' : w≤A.2-1
      · have H' := hmono (A.1-1) hw';linarith
      · have H' := hmono (A.1-1) (show A.2≤w by omega);linarith
  rcases le_total M.1 L.1 with h|h
  · exact hne (distinguish x y h (by change 0<L.1 ∨ 0<M.1 at hpos;change 0<L.1;omega) hvalue)
  · exact hne (distinguish y x h (by change 0<L.1 ∨ 0<M.1 at hpos;change 0<M.1;omega) hvalue.symm).symm

#print axioms birthLabel_distinct_value
end KpzJumpAudit
