import JumpAncestorIntegerShift

noncomputable section
namespace KpzJumpAudit

/-- Restricting a two-sided model to nonnegative sites makes no
difference at any terminal whose backward cone stays nonnegative. -/
theorem intValue_nat_agrees (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) :
    ∀ t x : ℕ,t≤x→layerValue (fun y=>Z y) (fun t y=>ω t y) b d t x =
      intValue Z ω b d t x := by
  intro t
  induction t with
  | zero => intro x hx;rfl
  | succ t ih =>
    intro x hx
    have hx0 : x≠0 := by omega
    rw [layerValue,if_neg hx0,intValue,ih x (by omega),ih (x-1) (by omega)]
    rw [Int.ofNat_sub (by omega : 1≤x)]
    rfl

theorem intParent_nat_agrees (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) (t x : ℕ)
    (hx : t+1≤x) :
    (layerParent (fun y=>Z y) (fun t y=>ω t y) b d t x:ℤ)=intParent Z ω b d t x := by
  have hx0 : x≠0 := by omega
  unfold layerParent intParent
  rw [intValue_nat_agrees Z ω b d t x (by omega),
      intValue_nat_agrees Z ω b d t (x-1) (by omega),Int.ofNat_sub (by omega : 1≤x)]
  simp only [hx0,false_or]
  norm_num only [Int.ofNat_one]
  by_cases h : intValue Z ω b d t ((x:ℤ)-1)-d < intValue Z ω b d t x
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,Int.ofNat_sub (by omega : 1≤x)]
    norm_num

theorem intAncestor_nat_agrees (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) :
    ∀ t x : ℕ,t≤x →
      (chainAncestor (layerParent (fun y=>Z y) (fun t y=>ω t y) b d) t x:ℤ)=
        intAncestor Z ω b d t x := by
  intro t
  induction t with
  | zero => intro x hx;rfl
  | succ t ih =>
    intro x hx
    rw [chainAncestor,intAncestor]
    have H := layerParent_step (fun y=>Z y) (fun t y=>ω t y) b d t x
    rw [ih _ (by omega),intParent_nat_agrees Z ω b d t x hx]

/-- Locality of the finite dynamic program on the exact backward cone,
even when arbitrary data outside the cone are changed. -/
theorem layerValue_cone (Z Z' : ℕ→ℝ) (ω ω' : ℕ→ℕ→ℝ) (b d : ℝ) :
    ∀ t x : ℕ, (∀ y,x-t≤y→y≤x→Z y=Z' y) →
      (∀ u y,u≤t→x-(t-u)≤y→y≤x→ω u y=ω' u y) →
      layerValue Z ω b d t x=layerValue Z' ω' b d t x := by
  intro t
  induction t with
  | zero => intro x hZ hω;exact hZ x (by omega) le_rfl
  | succ t ih =>
    intro x hZ hω
    rw [layerValue,layerValue]
    have h1 := ih x (fun y hy hxy=>hZ y (by omega) hxy)
      (fun u y hu hy hxy=>hω u y (by omega) (by omega) hxy)
    have h2 := ih (x-1) (fun y hy hxy=>hZ y (by omega) (by omega))
      (fun u y hu hy hxy=>hω u y (by omega) (by omega) (by omega))
    rw [h1,h2,hω (t+1) x le_rfl (by omega) le_rfl]

#print axioms intAncestor_nat_agrees
#print axioms layerValue_cone
end KpzJumpAudit
