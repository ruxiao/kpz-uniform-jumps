import JumpWidthPowerShrink

noncomputable section
namespace KpzJumpAudit

/-- Choose a single block multiplier shrinking normalized widths by
any prescribed fixed factor. -/
theorem neighbor_power_selection (κ C ε : ℝ) (hκ:0<κ) (hC:0<C) (hε:0<ε) :
    ∃ N : ℕ,1<N ∧ C*(N:ℝ)^(1-κ)≤ε*N := by
  let N := ⌈(C/ε)^(1/κ)⌉₊+2
  have hN : 1<N := by unfold N;omega
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hceil : (C/ε)^(1/κ)≤(N:ℝ) := by
    exact (Nat.le_ceil ((C/ε)^(1/κ))).trans (by exact_mod_cast (show ⌈(C/ε)^(1/κ)⌉₊≤N by unfold N;omega))
  have hpow := Real.rpow_le_rpow (by positivity : 0≤(C/ε)^(1/κ)) hceil hκ.le
  rw [←Real.rpow_mul (by positivity : 0≤C/ε),one_div,inv_mul_cancel₀ hκ.ne',Real.rpow_one] at hpow
  have hp := (div_le_iff₀ hε).1 hpow
  have hmul := mul_le_mul_of_nonneg_right hp (by positivity : 0≤(N:ℝ)^(1-κ))
  have hprod : (N:ℝ)^κ*(N:ℝ)^(1-κ)=N := by rw [←Real.rpow_add hNr];ring_nf;simp
  refine ⟨N,hN,?_⟩
  calc
    C*(N:ℝ)^(1-κ)≤ε*((N:ℝ)^κ*(N:ℝ)^(1-κ)) := by linarith only [hmul]
    _=ε*N := by rw [hprod]

#print axioms neighbor_power_selection
end KpzJumpAudit
