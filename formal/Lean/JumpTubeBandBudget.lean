import JumpTubeCutoff

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set Real Filter
namespace KpzJumpAudit.FiniteLPP

private theorem tube_band_exp_cost {C γ F β : ℝ} (hC : 0 < C) (hF : 0 < F)
    (p : ℕ) (h₁ : C + 8 ≤ γ*((p:ℝ)+1)) (h₂ : F + 4 ≤ β*((p:ℝ)+1)) :
    C*((2:ℝ)^p)^2 * exp (-γ*√(((p:ℝ)+1)^6)) ≤
      exp (-((↑(2*p:ℕ):ℝ)*((↑(2*p:ℕ):ℝ)+3))) ∧
    F*exp (-β*√(((p:ℝ)+1)^6)) ≤ exp (-2*(↑(2*p:ℕ):ℝ)) := by
  have he (y : ℝ) : y ≤ exp y := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have htwo : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : ((2:ℝ)^p)^2 ≤ exp (2*(p:ℝ)) := by
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) htwo p) 2).trans_eq ?_
    rw [← Real.exp_nat_mul,mul_one,sq,← Real.exp_add,two_mul]
  have hs : √(((p:ℝ)+1)^6) = ((p:ℝ)+1)^3 := by
    rw [show 6 = 3*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)]
  have hx : (1:ℝ) ≤ ((p:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
  rw [hs]
  constructor
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul (he C) hpow (by positivity)
      (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    push_cast
    nlinarith only [hp,sq_nonneg (p:ℝ),mul_le_mul_of_nonneg_left hx hC.le,
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((p:ℝ)+1))]
  · refine (mul_le_mul_of_nonneg_right (he F) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    push_cast
    nlinarith only [hp,sq_nonneg (p:ℝ),mul_le_mul_of_nonneg_left hx hF.le,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg ((p:ℝ)+1))]

/-- A common polynomial choice of tube inflation, separation, cell gap
and per-cell cutoff. The costs are uniform for every band up to 2^p. -/
theorem tube_band_budget {a b : ℝ} (P : TubeScales a b) (A B c C γ F β : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hC : 0 < C) (hγ : 0 < γ)
    (hF : 0 < F) (hβ : 0 < β) :
    ∃ (p₀ r : ℕ) (D : ℝ), 0 < D ∧ ∀ p : ℕ, p₀ ≤ p →
      ∃ (z : ℝ) (q g l : ℕ), 1 ≤ z ∧ 0 < q ∧ 2 ≤ g ∧ 0 < l ∧
        2*(A*z)*P.K ≤ P.c*(q:ℝ)^P.κ ∧ P.price*q < (c/8)^2*(g:ℝ)^2 ∧
        2*(B*z*q)*Real.exp 2 ≤ (g:ℝ) ∧
        C*((2:ℝ)^p)^2 * Real.exp (-γ*Real.sqrt z) ≤
          Real.exp (-((↑(2*p:ℕ):ℝ)*((↑(2*p:ℕ):ℝ)+3))) ∧
        F*Real.exp (-β*Real.sqrt (l:ℝ)) ≤ Real.exp (-2*(↑(2*p:ℕ):ℝ)) ∧
        ((↑((2*p+1)*g:ℕ):ℝ)*(l:ℝ)^20) ≤ D*((p:ℝ)+1)^r := by
  let n := ⌈7/P.κ⌉₊
  have hn : (7:ℝ) ≤ (n:ℝ)*P.κ := (div_le_iff₀ P.hκ).mp (Nat.le_ceil _)
  have hlarge (y : ℝ) : ∀ᶠ p : ℕ in atTop, y < (p:ℝ)+1 := by
    obtain ⟨N,hN⟩ := exists_nat_gt y
    filter_upwards [eventually_ge_atTop N] with p hp
    exact hN.trans_le ((Nat.cast_le.mpr hp).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨p₀,hlarge'⟩ := eventually_atTop.1
    ((hlarge 2).and ((hlarge (2*A*P.K/P.c + 2*B*exp 2)).and ((hlarge (P.price/(c/8)^2)).and
      ((hlarge ((C+8)/γ)).and (hlarge ((F+4)/β))))))
  refine ⟨p₀,n+128,2,by norm_num,?_⟩
  intro p hp
  obtain ⟨h₀,hcost,h₂,h₄,h₅⟩ := hlarge' p hp
  let x := (p:ℝ)+1
  have hx : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 2).trans h₀.le
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hpc := P.hc
  have h₁ : 2*A*P.K/P.c < x :=
    lt_trans (lt_add_of_pos_right _ (mul_pos (mul_pos two_pos hB) (Real.exp_pos _))) hcost
  have h₃ : 2*B*exp 2 < x := lt_trans
    (lt_add_of_pos_left _ (div_pos (mul_pos (mul_pos two_pos hA) (zero_lt_one.trans_le P.hK)) hpc))
    hcost
  have hγ' : C+8 ≤ γ*x := by rw [mul_comm]; exact (div_le_iff₀ hγ).mp h₄.le
  have hβ' : F+4 ≤ β*x := by rw [mul_comm]; exact (div_le_iff₀ hβ).mp h₅.le
  obtain ⟨hdec,hdec'⟩ := tube_band_exp_cost hC hF p hγ' hβ'
  have hg : 2 ≤ (p+1)^(n+7) := by
    have hp : (2:ℝ) ≤ ((p:ℝ)+1)^(n+7) := h₀.le.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ n+7 by omega))
    exact_mod_cast hp
  refine ⟨x^6,(p+1)^n,(p+1)^(n+7),(p+1)^6,one_le_pow₀ hx,by positivity,hg,
    by positivity,?_,?_,?_,hdec,?_,?_⟩
  · push_cast
    have hcoef : 2*A*P.K ≤ P.c*x := by rw [mul_comm P.c]; exact (div_le_iff₀ hpc).mp h₁.le
    have hpow : x^7 ≤ (x^n)^P.κ := by
      rw [← Real.rpow_natCast_mul hx'.le]
      rw [← Real.rpow_natCast x 7]
      exact Real.rpow_le_rpow_of_exponent_le hx (by simpa using hn)
    calc
      2*(A*x^6)*P.K = 2*A*P.K*x^6 := by ring
      _ ≤ P.c*x*x^6 := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = P.c*x^7 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hpc.le
  · push_cast
    have hcoef : P.price < (c/8)^2*x := by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < (c/8)^2)).mp h₂
    calc
      P.price*x^n < (c/8)^2*x*x^n := mul_lt_mul_of_pos_right hcoef (by positivity)
      _ = (c/8)^2*x^(n+1) := by rw [pow_succ]; ring
      _ ≤ (c/8)^2*(x^(n+7))^2 := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (sq_nonneg _)
  · push_cast
    calc
      2*(B*x^6*x^n)*exp 2 = 2*B*exp 2*(x^6*x^n) := by ring
      _ ≤ x*(x^6*x^n) := mul_le_mul_of_nonneg_right h₃.le (by positivity)
      _ = x^(n+7) := by rw [pow_add]; ring
  · push_cast at hdec' ⊢
    exact hdec'
  · push_cast
    have hlin : 2*(p:ℝ)+1 ≤ 2*x := by unfold x; linarith
    calc
      (2*(p:ℝ)+1)*x^(n+7)*(x^6)^20 ≤ 2*x*x^(n+7)*(x^6)^20 := by gcongr
      _ = 2*x^(n+128) := by rw [pow_add,pow_add]; ring

#print axioms tube_band_budget
end KpzJumpAudit.FiniteLPP
