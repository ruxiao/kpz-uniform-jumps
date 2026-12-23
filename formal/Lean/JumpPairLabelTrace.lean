import JumpPairLabelShift
import JumpTiltTraceOrder

noncomputable section
open Classical LPP.Profile
namespace KpzJumpAudit

/-- The label at a positive layer j is exactly a common backwards
prefix ending at that birth, before the first disagreement. -/
theorem pairLabel_trace (F G : ℤ→Row) (base : ℤ) (n j : ℕ) (hj : 0<j) (hjn : j≤n)
    (x y : ℤ) :
    pairLabel F G base n x=(j,y) ↔
      (∀ k≤n-j,backTrace F k (base+n) x=backTrace G k (base+n) x) ∧
      backTrace F (n-j) (base+n) x=y ∧ pairBirth F G (base+j) y := by
  induction n generalizing x with
  | zero=>omega
  | succ n ih=>
    rw [pairLabel_succ]
    by_cases h : j=n+1
    · subst j
      simp only [Nat.sub_self,backTrace,Nat.le_zero]
      by_cases hb : pairBirth F G (base+(n+1:ℕ)) x
      · rw [if_pos hb]
        constructor
        · intro he;have H := congrArg (fun p : ℕ×ℤ=>p.2) he
          change x=y at H
          subst y
          exact ⟨fun k hk=>by subst k;rfl,rfl,hb⟩
        · rintro ⟨_,rfl,_⟩;rfl
      · rw [if_neg hb]
        constructor
        · intro he
          have H := (pairLabel_bounds F G base n (rowParent (F (base+n)) x)).1
          rw [he] at H;simp at H
        · rintro ⟨_,rfl,H⟩;exact False.elim (hb H)
    · have hjn' : j≤n := by omega
      have hk : n+1-j=n-j+1 := by omega
      have ht : base+((n+1:ℕ):ℤ)-1=base+(n:ℤ) := by push_cast;ring
      by_cases hb : pairBirth F G (base+(n+1:ℕ)) x
      · rw [if_pos hb]
        constructor
        · intro he;have H := congrArg (fun p : ℕ×ℤ=>p.1) he;change n+1=j at H;omega
        · rintro ⟨H,_,_⟩
          have HH := H 1 (by omega)
          simp only [backTrace,ht] at HH
          exact False.elim (hb (by rw [ht];exact HH))
      · rw [if_neg hb,ih hjn']
        have he : rowParent (F (base+n)) x=rowParent (G (base+n)) x := by
          unfold pairBirth at hb
          rw [ht] at hb
          exact not_not.mp hb
        rw [hk]
        simp only [backTrace,ht]
        constructor
        · rintro ⟨H,Hx,Hb⟩
          refine ⟨?_,Hx,Hb⟩
          intro k hk'
          cases k with
          | zero=>rfl
          | succ k=>
            simp only [backTrace,ht,←he]
            exact H k (by omega)
        · rintro ⟨H,Hx,Hb⟩
          refine ⟨?_,Hx,Hb⟩
          intro k hk'
          have HH := H (k+1) (by omega)
          simpa only [backTrace,ht,←he] using HH

theorem pairLabel_zero_ancestor (F G : ℤ→Row) (base : ℤ) (n : ℕ) (x y : ℤ)
    (h : pairLabel F G base n x=(0,y)) :
    backTrace F n (base+n) x=y := by
  induction n generalizing x with
  | zero=>exact congrArg (fun p : ℕ×ℤ=>p.2) h
  | succ n ih=>
    rw [pairLabel_succ] at h
    by_cases hb : pairBirth F G (base+(n+1:ℕ)) x
    · rw [if_pos hb] at h
      have H := congrArg (fun p : ℕ×ℤ=>p.1) h
      simp at H
    · rw [if_neg hb] at h
      have ht : base+((n+1:ℕ):ℤ)-1=base+(n:ℤ) := by push_cast;ring
      simpa only [backTrace,ht] using ih _ h

#print axioms pairLabel_trace
#print axioms pairLabel_zero_ancestor
end KpzJumpAudit
