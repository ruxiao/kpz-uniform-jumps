import JumpTubeIndependent

noncomputable section
open Classical MeasureTheory ProbabilityTheory Set LPP LPP.Stationary
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Turn a polynomial threshold and exponential failure probability
indexed by integers into a stretched exponential in the threshold.
The constants include all small thresholds and are uniform in X. -/
theorem tube_stretched_of_discrete (p₀ : ℕ) {m D K c : ℝ}
    (hm : 0 < m) (hD : 0 < D) (hK : 0 ≤ K) (hc : 0 < c)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (h : ∀ p : ℕ, p₀ ≤ p →
      μ.real {ω | D*((p:ℝ)+1)^m ≤ X ω} ≤ K * Real.exp (-c*p))
    (z : ℝ) (hz : 0 ≤ z) :
    μ.real {ω | z ≤ X ω} ≤
      ((K+1)*Real.exp (c*((p₀:ℝ)+2))) * Real.exp (-(c/D^(m⁻¹)) * z^(m⁻¹)) := by
  let t := (z/D)^(m⁻¹)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : -(c/D^(m⁻¹)) * z^(m⁻¹) = -c*t := by
    unfold t
    rw [Real.div_rpow hz hD.le]
    ring
  rw [he, mul_assoc, ← Real.exp_add]
  have hx : t < (⌊t⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases hsmall : ⌊t⌋₊ ≤ p₀
  · have htu : t ≤ (p₀:ℝ)+2 := by
      have h₁ : (⌊t⌋₊:ℝ) ≤ p₀ := by exact_mod_cast hsmall
      linarith
    exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left htu hc.le])))
  let p := ⌊t⌋₊ - 1
  have hp : p₀ ≤ p := by unfold p; omega
  have hpf : (⌊t⌋₊:ℝ) = (p:ℝ) + 1 := by
    exact_mod_cast (show ⌊t⌋₊ = p + 1 by unfold p; omega)
  have hpt : (p:ℝ) + 1 ≤ t := hpf.symm.trans_le (Nat.floor_le ht)
  have hthr : D*((p:ℝ)+1)^m ≤ z := calc
    _ ≤ D*t^m := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hpt hm.le) hD.le
    _ = z := by
      rw [show t^m = z/D from Real.rpow_inv_rpow (by positivity) hm.ne', mul_div_cancel₀ _ hD.ne']
  have ht' : t ≤ (p:ℝ) + p₀ + 2 := by linarith [Nat.cast_nonneg (α := ℝ) p₀]
  exact (measureReal_mono (fun _ hω => hthr.trans hω)).trans ((h p hp).trans
    (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left ht' hc.le])) (Real.exp_pos _).le (by positivity)))

/-- Natural polynomial degrees as they arise after multiplying the
numbers of scales, occupied cells and visits per occupied cell. -/
theorem tube_stretched_nat (p₀ m : ℕ) {D K c : ℝ}
    (hm : 0 < m) (hD : 0 < D) (hK : 0 ≤ K) (hc : 0 < c)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (h : ∀ p : ℕ, p₀ ≤ p →
      μ.real {ω | D*((p:ℝ)+1)^m ≤ X ω} ≤ K * Real.exp (-c*p))
    (z : ℝ) (hz : 0 ≤ z) :
    μ.real {ω | z ≤ X ω} ≤
      ((K+1)*Real.exp (c*((p₀:ℝ)+2))) * Real.exp (-(c/D^((m:ℝ)⁻¹)) * z^((m:ℝ)⁻¹)) := by
  refine tube_stretched_of_discrete p₀ (m := (m:ℝ)) (by positivity) hD hK hc μ X ?_ z hz
  simpa only [Real.rpow_natCast] using h

#print axioms tube_stretched_of_discrete
#print axioms tube_stretched_nat
end KpzJumpAudit.FiniteLPP
