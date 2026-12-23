import JumpBirthLocal

noncomputable section
open Classical
namespace KpzJumpAudit.FiniteLPP

private theorem birth_power_scale (m k : ℕ) (hkm : k+1 ≤ 4*m)
    (A W C₁ C₃ : ℝ) (hA : 0 ≤ A) (h₁ : 0 < C₁) (h₃ : 0 < C₃)
    (hT : ((3*m:ℕ):ℝ) ≤ C₁*W*A^2) (hW : W ≤ C₃*A^2) :
    ((k:ℝ)+1)^((5:ℝ)/4) ≤ 4 * (4*C₁*C₃)^((1:ℝ)/4) * m * A := by
  have hk : (k:ℝ)+1 ≤ 4*m := by exact_mod_cast hkm
  have hpow : (k:ℝ)+1 ≤ (4*C₁*C₃)*A^4 := by
    calc
      (k:ℝ)+1 ≤ 4 * ((3*m:ℕ):ℝ) := by push_cast; linarith
      _ ≤ 4*(C₁*W*A^2) := by gcongr
      _ ≤ 4*(C₁*(C₃*A^2)*A^2) := by gcongr
      _ = (4*C₁*C₃)*A^4 := by ring
  have hroot : ((k:ℝ)+1)^((1:ℝ)/4) ≤ (4*C₁*C₃)^((1:ℝ)/4)*A := by
    refine (Real.rpow_le_rpow (by positivity) hpow (show (0:ℝ) ≤ 1/4 by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hA]
    norm_num
  rw [show (5:ℝ)/4 = 1+1/4 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  exact (mul_le_mul hk hroot (by positivity) (by positivity)).trans_eq (by ring)

/-- The local probability bound has cost proportional to the radius in
tilt space after rescaling by the desired age power. A crude uniform
lower radius suffices for the finite subdivision. -/
theorem birth_local_scaling (r m k : ℕ) (hkm : k+1 ≤ 4*m)
    (d ε K C₁ C₂ C₃ : ℝ) (hε : 0 < ε) (h₁ : 0 < C₁) (h₃ : 0 < C₃)
    (hs : let A := birthScale m d
          let W := (birthWidth r m d : ℝ)
          ((3*m:ℕ):ℝ) ≤ C₁*W*A^2 ∧ A^2 ≤ C₂*W ∧ W ≤ C₃*A^2) :
    let A := birthScale m d
    let W := (birthWidth r m d : ℝ)
    let R := ε*A/W
    ε / ((3*m+1:ℕ):ℝ) ≤ R ∧ R ≤ ε*C₂ ∧
      ∀ P : ℝ, 0 ≤ P → (m:ℝ)*W*P ≤ K →
        ((k:ℝ)+1)^((5:ℝ)/4)*P ≤ (4*(4*C₁*C₃)^((1:ℝ)/4)*K/ε)*R := by
  let A := birthScale m d
  let W := (birthWidth r m d : ℝ)
  have hA : 1 ≤ A := birthScale_ge_one m d
  have ha : 0 < A := by linarith
  have hw : 0 < W := by
    have h₀ : 0 ≤ W := Nat.cast_nonneg _
    by_contra! h
    have hz := le_antisymm h h₀
    have h' : A^2 ≤ C₂*W := hs.2.1
    rw [hz, mul_zero] at h'
    nlinarith
  have hW : W ≤ ((3*m+1:ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    unfold birthWidth timeWidth timeBand
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  refine ⟨div_le_div₀ (mul_nonneg hε.le ha.le) (le_mul_of_one_le_right hε.le hA) hw hW, ?_, ?_⟩
  · have hh : A ≤ C₂ * W :=
      (show A ≤ A^2 by nlinarith).trans hs.2.1
    apply (div_le_iff₀ hw).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh hε.le
  · intro P hP hrate
    let D := 4*(4*C₁*C₃)^((1:ℝ)/4)
    have hd : 0 < D := by unfold D; positivity
    calc
      ((k:ℝ)+1)^((5:ℝ)/4)*P ≤ (D*m*A)*P :=
        mul_le_mul_of_nonneg_right
          (birth_power_scale m k hkm A W C₁ C₃ ha.le h₁ h₃ hs.1 hs.2.2) hP
      _ = D*A/W*((m:ℝ)*W*P) := by field_simp
      _ ≤ D*A/W*K := mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = (D*K/ε)*(ε*A/W) := by field_simp

#print axioms birth_local_scaling
end KpzJumpAudit.FiniteLPP
