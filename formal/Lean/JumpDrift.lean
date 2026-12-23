import JumpWidth

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Approximate additive function on a finite interval with zero endpoint
values. Wrapping around costs at most twice the defect; averaging over
the entire cyclic group removes all accumulated error. -/
theorem cyclic_average_defect (T : ℕ) (hT : 0 < T) (f : ℕ → ℝ) (W : ℝ)
    (hW : 0 ≤ W) (h0 : f 0 = 0) (hLast : f T = 0)
    (hadd : ∀ l m, l+m ≤ T → |f (l+m)-f l-f m| ≤ W)
    (r : ℕ) (hr : r ≤ T) : |f r| ≤ 2*W := by
  classical
  rcases lt_or_eq_of_le hr with hr' | rfl
  · letI : NeZero T := ⟨Nat.ne_of_gt hT⟩
    let R : Fin T := ⟨r,hr'⟩
    have hwrap (j : Fin T) : |f (R+j).val-f r-f j.val| ≤ 2*W := by
      rw [Fin.val_add]
      change |f ((r+j.val)%T)-f r-f j.val| ≤ 2*W
      by_cases h : r+j.val < T
      · rw [Nat.mod_eq_of_lt h]
        exact (hadd r j.val h.le).trans (by linarith)
      · let a := T-r
        have hra : r+a=T := by omega
        have haj : a ≤ j.val := by dsimp [a];omega
        have hj' : a+(j.val-a)=j.val := by omega
        have hmod : (r+j.val)%T=j.val-a := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp [a]
          omega
        rw [hmod]
        have h1 := hadd r a hra.le
        rw [hra,hLast] at h1
        have h2 := hadd a (j.val-a) (by omega)
        rw [hj'] at h2
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
    have hperm : (∑ j : Fin T, f (R+j).val) = ∑ j : Fin T, f j.val := by
      exact Finset.sum_bijective (Equiv.addLeft R) (Equiv.addLeft R).bijective
        (fun _ => by simp) (fun _ _ => rfl)
    have hsum : |(∑ j : Fin T, (f (R+j).val-f r-f j.val))| ≤ (T:ℝ)*(2*W) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        (∑ j : Fin T, |f (R+j).val-f r-f j.val|) ≤ ∑ _ : Fin T, 2*W :=
          Finset.sum_le_sum fun j _ => hwrap j
        _ = _ := by simp
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hperm] at hsum
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have he : (∑ j : Fin T, f j.val)-(T:ℝ)*f r-(∑ j : Fin T, f j.val) =
        -((T:ℝ)*f r) := by ring
    rw [he,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg T)] at hsum
    exact le_of_mul_le_mul_left hsum (Nat.cast_pos.mpr hT)
  · rw [hLast,abs_zero]
    linarith

/-- The actual preferred endpoint deviates from its mean velocity by
at most twice the actual width W_T in §13.1. -/
theorem preferredPos_linear_drift (T : ℕ) (hT : 0 < T)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 3 ≤ K) (r : ℕ) (hr : r ≤ T) :
    |(preferredPos r μ b d:ℝ) -
        (preferredPos T μ b d:ℝ)/(T:ℝ)*(r:ℝ)| ≤ 2*(timeWidth T μ b d K:ℝ) := by
  let f (j : ℕ) := (preferredPos j μ b d:ℝ) -
        (preferredPos T μ b d:ℝ)/(T:ℝ)*(j:ℝ)
  have h0 : f 0=0 := by simp [f,preferredPos_zero]
  have hLast : f T=0 := by
    unfold f
    rw [div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hT)),sub_self]
  have hadd (l m : ℕ) (hlm : l+m ≤ T) :
      |f (l+m)-f l-f m| ≤ (timeWidth T μ b d K:ℝ) := by
    have he : f (l+m)-f l-f m =
        (preferredPos (l+m) μ b d:ℝ)-(preferredPos l μ b d:ℝ)-(preferredPos m μ b d:ℝ) := by
      unfold f
      push_cast
      ring
    rw [he]
    exact preferred_add_defect T l m hlm μ hμ b d K hK
  exact cyclic_average_defect T hT f _ (Nat.cast_nonneg _) h0 hLast hadd r hr

#print axioms cyclic_average_defect
#print axioms preferredPos_linear_drift
end KpzJumpAudit.FiniteLPP
