import JumpBirthLabels

noncomputable section
open Classical
namespace KpzJumpAudit

def bottomAncestor (P : ℕ→ℤ→ℤ) : ℕ→ℤ→ℤ
  | 0,x=>x
  | n+1,x=>bottomAncestor P n (P (n+1) x)

theorem bottomAncestor_mono (P : ℕ→ℤ→ℤ) (hP : ∀ n, Monotone (P (n+1))) (n : ℕ) :
    Monotone (bottomAncestor P n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => exact ih.comp (hP n)

theorem birthLabel_bottom (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) (n : ℕ) (x : ℤ)
    (h : (birthLabel B P n x).1=0) :
    (birthLabel B P n x).2=bottomAncestor P n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases hb : B (n+1) x
    · simp [birthLabel,hb] at h
    · simp only [birthLabel,if_neg hb,bottomAncestor]
      apply ih
      simpa [birthLabel,hb] using h

theorem birthLabel_interval (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) (Z : ℕ→ℤ→ℝ)
    (hmono : ∀ n,Monotone (Z n)) (hP : ∀ n,Monotone (P (n+1)))
    (hcopy : ∀ n x, ¬B (n+1) x → Z (n+1) x=Z n (P (n+1) x))
    (hbirth : ∀ n x,B (n+1) x → Z n (x-1)<Z (n+1) x ∧ Z (n+1) x<Z n x)
    (n : ℕ) (x y z : ℤ) (hxy : x≤y) (hyz : y≤z)
    (hlabel : birthLabel B P n x=birthLabel B P n z) :
    birthLabel B P n x=birthLabel B P n y := by
  have hz : Z n x=Z n z := by
    rw [birthLabel_value B P Z hcopy n x,birthLabel_value B P Z hcopy n z,hlabel]
  have hy : Z n x=Z n y := le_antisymm (hmono n hxy) ((hmono n hyz).trans_eq hz.symm)
  by_contra hne
  have hzero : (birthLabel B P n x).1=0 ∧ (birthLabel B P n y).1=0 := by
    by_contra! H
    have hpos : 0<(birthLabel B P n x).1 ∨ 0<(birthLabel B P n y).1 := by omega
    exact birthLabel_distinct_value B P Z hmono hcopy hbirth n x y hne hpos hy
  have hzeroz : (birthLabel B P n z).1=0 := by rw [←hlabel];exact hzero.1
  have hx := birthLabel_bottom B P n x hzero.1
  have hy' := birthLabel_bottom B P n y hzero.2
  have hz' := birthLabel_bottom B P n z hzeroz
  have ha : bottomAncestor P n x=bottomAncestor P n z := by rw [←hx,←hz',hlabel]
  have hA := bottomAncestor_mono P hP n
  have ha' : bottomAncestor P n x=bottomAncestor P n y :=
    le_antisymm (hA hxy) ((hA hyz).trans_eq ha.symm)
  exact hne (Prod.ext (hzero.1.trans hzero.2.symm) (hx.trans (ha'.trans hy'.symm)))

/-- A label class lies in the deterministic finite interval [site,site+n].
If its predecessor differs, that terminal is its unique class start. -/
theorem birthLabel_class_start_unique (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) (Z : ℕ→ℤ→ℝ)
    (hmono : ∀ n,Monotone (Z n)) (hP : ∀ n,Monotone (P (n+1)))
    (hcopy : ∀ n x, ¬B (n+1) x → Z (n+1) x=Z n (P (n+1) x))
    (hbirth : ∀ n x,B (n+1) x → Z n (x-1)<Z (n+1) x ∧ Z (n+1) x<Z n x)
    (n : ℕ) (x y : ℤ) (he : birthLabel B P n x=birthLabel B P n y)
    (hx : birthLabel B P n (x-1)≠birthLabel B P n x)
    (hy : birthLabel B P n (y-1)≠birthLabel B P n y) : x=y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact hy ((birthLabel_interval B P Z hmono hP hcopy hbirth n x (y-1) y (by omega) (by omega) he).symm.trans he)
  · exact hx ((birthLabel_interval B P Z hmono hP hcopy hbirth n y (x-1) x (by omega) (by omega) he.symm).symm.trans he.symm)

/-- Every birth-class start is a strict increment; any strict increment
is some class start (possibly an unmarked initial label). -/
theorem birthLabel_increment_sandwich (B : ℕ→ℤ→Prop) (P : ℕ→ℤ→ℤ) (Z : ℕ→ℤ→ℝ)
    (hmono : ∀ n,Monotone (Z n))
    (hcopy : ∀ n x, ¬B (n+1) x → Z (n+1) x=Z n (P (n+1) x))
    (hbirth : ∀ n x,B (n+1) x → Z n (x-1)<Z (n+1) x ∧ Z (n+1) x<Z n x)
    (n : ℕ) (x : ℤ) :
    (birthLabel B P n (x-1)≠birthLabel B P n x ∧ 0<(birthLabel B P n x).1 →
      Z n (x-1)<Z n x) ∧
    (Z n (x-1)<Z n x → birthLabel B P n (x-1)≠birthLabel B P n x) := by
  constructor
  · rintro ⟨hne,hpos⟩
    exact lt_of_le_of_ne (hmono n (by omega)) (birthLabel_distinct_value B P Z hmono hcopy hbirth n (x-1) x hne (Or.inr hpos))
  · intro h he
    have hval : Z n (x-1)=Z n x := by
      rw [birthLabel_value B P Z hcopy n (x-1),birthLabel_value B P Z hcopy n x,he]
    exact (ne_of_lt h) hval

#print axioms birthLabel_interval
#print axioms birthLabel_class_start_unique
#print axioms birthLabel_increment_sandwich
end KpzJumpAudit
