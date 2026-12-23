import JumpScaleAdd

noncomputable section
namespace KpzJumpAudit.FiniteLPP

/-- At a record time t, the first smaller scale u reaches εA but
overshoots by at most a factor two, and 4u<t. -/
theorem first_smaller_record_scale (a : ℕ → ℝ) (hmono : Monotone a)
    (hsub : ∀ m n, a (m+n)≤a m+a n)
    (t : ℕ) (ε : ℝ) (he : 0<ε) (he8 : 8*ε<1)
    (hA : 0<a t) (hsmall : a 1<ε*a t) :
    ∃ u : ℕ, 0<u ∧ 4*u<t ∧ ε*a t≤a u ∧ a u≤2*ε*a t := by
  have ht : ε*a t≤a t := by nlinarith only [he8,hA,mul_lt_mul_of_pos_right (show ε<1 by linarith) hA]
  let p (u : ℕ) := ε*a t≤a u
  have hex : ∃ u, p u := ⟨t,ht⟩
  let u := Nat.find hex
  have hu : p u := Nat.find_spec hex
  have hu1 : 1<u := by
    by_contra! h
    have hh := hmono h
    exact (not_lt_of_ge (hu.trans hh)) hsmall
  have hprev : ¬p (u-1) := Nat.find_min hex (by omega : u-1<u)
  have hprev' : a (u-1)<ε*a t := lt_of_not_ge hprev
  have hstep := hsub (u-1) 1
  rw [show u-1+1=u by omega] at hstep
  have hu2 : a u≤2*ε*a t := by linarith only [hprev',hsmall,hstep]
  have hfour : a (4*u)≤4*a u := by
    have h2 := hsub u u
    have h4 := hsub (u+u) (u+u)
    rw [show 4*u=(u+u)+(u+u) by omega]
    linarith only [h2,h4]
  have hut : 4*u<t := by
    by_contra! h
    have H := hmono h
    have H' := mul_le_mul_of_nonneg_left hu2 (by norm_num : (0:ℝ)≤4)
    have H'' := mul_lt_mul_of_pos_right he8 hA
    nlinarith only [H,hfour,H',H'']
  exact ⟨u,by omega,hut,hu,hu2⟩

#print axioms first_smaller_record_scale
end KpzJumpAudit.FiniteLPP
