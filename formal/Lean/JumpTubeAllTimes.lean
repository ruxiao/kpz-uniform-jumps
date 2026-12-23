import JumpTubeTraceError

set_option maxHeartbeats 1400000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Reserve half the exponential decay uniformly in the time index.
The other half pays for a summable inverse-square bound. -/
theorem tube_trace_time_decay {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z k m : ℝ, 1 ≤ z → 0 < k → 0 < m →
      exp (-γ * √(z * (max 1 (k/m))^κ)) ≤
        A * m^2 * exp (-(γ/2) * √z) * (k^2)⁻¹ := by
  let p := ⌈2 / κ⌉₊
  let A := (Nat.factorial (2*p):ℝ)/(γ/2)^(2*p)
  have hp : 2 ≤ κ * (p:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp (Nat.le_ceil _)
  have hf : 0 < (Nat.factorial (2*p):ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro z k m hz hk hm
  let r := max 1 (k/m)
  let w := r^κ
  have hr : 1 ≤ r := le_max_left _ _
  have hw : 1 ≤ w := Real.one_le_rpow hr hκ.le
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hpw : (k/m)^2 ≤ w^p := by
    calc
      (k/m)^2 ≤ r^2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      _ = r^(2:ℝ) := (Real.rpow_two _).symm
      _ ≤ r^(κ*(p:ℝ)) := Real.rpow_le_rpow_of_exponent_le hr hp
      _ = w^p := Real.rpow_mul_natCast (zero_le_one.trans hr) κ p
  have h₁ : z ≤ z * w := le_mul_of_one_le_right hz'.le hw
  have h₂ : w ≤ z * w := le_mul_of_one_le_left hw'.le hz
  have hdec : exp (-(γ/2)*√(z*w)) ≤ A / (k/m)^2 := by
    refine (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt h₂) (by linarith : -(γ/2) ≤ 0))).trans ?_
    exact (exp_sqrt_polynomial (γ/2) w (by positivity) hw' p).trans
      (div_le_div_of_nonneg_left hA.le (by positivity) hpw)
  change exp (-γ * √(z*w)) ≤ _
  rw [show -γ * √(z*w) = -(γ/2)*√(z*w) + -(γ/2)*√(z*w) by ring,Real.exp_add]
  refine (mul_le_mul hdec (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt h₁) (by linarith : -(γ/2) ≤ 0)))
    (Real.exp_pos _).le (by positivity)).trans_eq ?_
  field_simp

/-- Union over all times for the actual tilt and the same realization.
The cut scale m may be chosen independently of the starting site. -/
theorem uniform_all_trace_error (a b Bm κ : ℝ) (hab : a ≤ b) (hBm : 0 < Bm) (hκ : 0 < κ) :
    ∃ C D γ : ℝ, 0 < C ∧ 0 < D ∧ 0 < γ ∧
    ∀ d ∈ Icc a b, ∀ f : UniformTilt Bm d, ∀ (t x : ℤ) (m : ℕ), 0 < m →
    ∀ z : ℝ, 1 ≤ z →
    (LPP.iid LPP.uniformWeights).real {ω | ∃ k : ℕ,
      D * z * (max 1 ((k:ℝ)/m))^κ * tubeW d k < traceError f t x k ω} ≤
      C * (m:ℝ)^2 * exp (-γ * √z) := by
  obtain ⟨C,D,γ,hC,hD,hγ,H⟩ := uniform_trace_error a b Bm hab hBm
  obtain ⟨A,hA,hdec⟩ := tube_trace_time_decay hγ hκ
  let u := fun k : ℕ => ((k:ℝ)^2)⁻¹
  have hu : Summable u := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hu₀ : 0 ≤ ∑' k, u k := tsum_nonneg (fun k => by unfold u; positivity)
  refine ⟨C*A*((∑' k, u k)+1),D,γ/2,by positivity,hD,by positivity,?_⟩
  intro d hd f t x m hm z hz
  let μ := LPP.iid LPP.uniformWeights
  let E := fun k : ℕ => {ω | D * z * (max 1 ((k:ℝ)/m))^κ * tubeW d k < traceError f t x k ω}
  let M := C * A * (m:ℝ)^2 * exp (-(γ/2)*√z)
  have hM : 0 ≤ M := by unfold M; positivity
  have hbound (k : ℕ) : μ.real (E k) ≤ M * u k := by
    rcases k.eq_zero_or_pos with rfl|hk
    · have he : E 0 = ∅ := by
        ext ω
        simp only [E,mem_ofPred_eq,traceError,backTrace,Nat.cast_zero,sub_self,mul_zero,
          add_zero,abs_zero,notMem_empty,iff_false,not_lt]
        have hw := tubeW_pos d 0
        have hz' := zero_lt_one.trans_le hz
        positivity
      rw [he,measureReal_empty]
      unfold u
      positivity
    · have hm' : (0:ℝ) < m := by exact_mod_cast hm
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      have hh := H d hd f t x k hk (z * (max 1 ((k:ℝ)/m))^κ)
        (one_le_mul_of_one_le_of_one_le hz (Real.one_le_rpow (le_max_left _ _) hκ.le))
      rw [← mul_assoc D z] at hh
      refine hh.trans ((mul_le_mul_of_nonneg_left
        (hdec z k m hz hk' hm') hC.le).trans_eq ?_)
      unfold M u
      ring
  have hb (k : ℕ) : μ (E k) ≤ ENNReal.ofReal (M*u k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E k))]
    exact ENNReal.ofReal_le_ofReal (hbound k)
  have hsum : μ (⋃ k, E k) ≤ ENNReal.ofReal (M * ∑' k, u k) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum (f := fun k => μ (E k)) (g := fun k => ENNReal.ofReal (M*u k)) hb).trans ?_)
    have hn (k : ℕ) : 0 ≤ M*u k := mul_nonneg hM (by unfold u; positivity)
    rw [← ENNReal.ofReal_tsum_of_nonneg hn (hu.mul_left M),tsum_mul_left]
  have hr := ENNReal.toReal_mono (by simp : ENNReal.ofReal (M * ∑' k, u k) ≠ ⊤) hsum
  rw [ENNReal.toReal_ofReal (mul_nonneg hM hu₀)] at hr
  have he : {ω | ∃ k : ℕ, D * z * (max 1 ((k:ℝ)/m))^κ * tubeW d k <
      traceError f t x k ω} = ⋃ k, E k := by ext ω; simp only [mem_iUnion,E,mem_ofPred_eq]
  rw [he]
  refine hr.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hM).trans_eq ?_)
  unfold M
  ring

#print axioms tube_trace_time_decay
#print axioms uniform_all_trace_error
end KpzJumpAudit.FiniteLPP
