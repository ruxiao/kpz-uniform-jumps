import JumpWidthPowerExtension

noncomputable section
namespace KpzJumpAudit

/-- A verified upper power comparison implies compact-uniform
sublinear widths with an explicit threshold, when W(1)≤2. -/
theorem width_shrink_from_power (S : Set ℝ) (W : ℝ→ℕ→ℝ) (κ C : ℝ)
    (hκ : 0<κ) (hκ' : κ<1) (hC : 0<C)
    (hW : ∀ d∈S, W d 1≤2)
    (H : ∀ d∈S,∀ T : ℕ,0<T→ W d T≤C*(T:ℝ)^(1-κ)*W d 1) :
    ∀ ε : ℝ,0<ε→∃ T₀ : ℕ,∀ d∈S,∀ T : ℕ,T₀≤T→W d T/(T:ℝ)≤ε := by
  intro ε hε
  let T₀ := ⌈(2*C/ε)^(1/κ)⌉₊+1
  refine ⟨T₀,?_⟩
  intro d hd T hT
  have hTpos : 0<T := by unfold T₀ at hT;omega
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hceil : (2*C/ε)^(1/κ)≤(T:ℝ) := by
    have H₀ := Nat.le_ceil ((2*C/ε)^(1/κ))
    have H₁ : (⌈(2*C/ε)^(1/κ)⌉₊:ℝ)≤T := by exact_mod_cast (show ⌈(2*C/ε)^(1/κ)⌉₊≤T by unfold T₀ at hT;omega)
    exact H₀.trans H₁
  have hTk := Real.rpow_le_rpow (by positivity : 0≤(2*C/ε)^(1/κ)) hceil hκ.le
  rw [←Real.rpow_mul (by positivity : 0≤2*C/ε),one_div,inv_mul_cancel₀ hκ.ne',Real.rpow_one] at hTk
  have hTk' := (div_le_iff₀ hε).1 hTk
  have h := (H d hd T hTpos).trans (mul_le_mul_of_nonneg_left (hW d hd) (by positivity))
  apply (div_le_iff₀ hTr).2
  have hprod : (T:ℝ)^(1-κ)*(T:ℝ)^κ=T := by rw [←Real.rpow_add hTr];ring_nf;simp
  have hmul := mul_le_mul_of_nonneg_right hTk' (by positivity : 0≤(T:ℝ)^(1-κ))
  calc
    W d T≤C*(T:ℝ)^(1-κ)*2 := h
    _≤ε*((T:ℝ)^(1-κ)*(T:ℝ)^κ) := by linarith only [hmul]
    _=ε*T := by rw [hprod]

#print axioms width_shrink_from_power
end KpzJumpAudit
