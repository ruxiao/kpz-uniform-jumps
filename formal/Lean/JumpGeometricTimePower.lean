import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace KpzJumpAudit

/-- A geometric contraction of a nonnegative normalized width, plus
bounded-factor control, gives a genuine power comparison. -/
theorem geometric_time_upper (Z : ℕ → ℝ) (N H : ℕ) (q D κ : ℝ)
    (hN : 1<N) (hH : 0<H) (hq : 1<q) (hD : 0<D)
    (hκ : 0<κ) (hκq : (N:ℝ)^κ≤q)
    (hZ : ∀ n,0≤Z n)
    (hstep : ∀ h,H≤h→ q*Z (N*h)≤Z h)
    (hrem : ∀ h T,H≤h→h≤T→T<N*h→Z T≤D*Z h) :
    ∀ h T,H≤h→h≤T→ ((T:ℝ)/h)^κ*Z T≤q*D*Z h := by
  intro h T hh hT
  have hhpos : 0<h := hH.trans_le hh
  have hTpos : 0<T := hhpos.trans_le hT
  let j := Nat.log N (T/h)
  have hj₁ : N^j≤T/h := Nat.pow_log_le_self N (by
    have : 0<T/h := Nat.div_pos hT hhpos
    omega)
  have hj₂ : T/h<N^(j+1) := Nat.lt_pow_succ_log_self hN _
  have hjlo : N^j*h≤T := (Nat.le_div_iff_mul_le hhpos).mp hj₁
  have hjhi : T<N^(j+1)*h := (Nat.div_lt_iff_lt_mul hhpos).mp hj₂
  have Hiter (k : ℕ) : q^k*Z (N^k*h)≤Z h := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : H≤N^k*h := hh.trans (by
        have hn : 1≤N^k := Nat.one_le_pow _ _ (by omega)
        exact calc h=1*h := by simp
          _≤N^k*h := Nat.mul_le_mul_right h hn)
      have hs := mul_le_mul_of_nonneg_left (hstep (N^k*h) hk) (by positivity : 0≤q^k)
      calc
        q^(k+1)*Z (N^(k+1)*h) = q^k*(q*Z (N*(N^k*h))) := by
          rw [pow_succ,pow_succ]; ring_nf
        _ ≤ q^k*Z (N^k*h) := hs
        _ ≤ Z h := ih
  have hbase : H≤N^j*h := hh.trans (by
    have hn : 1≤N^j := Nat.one_le_pow _ _ (by omega)
    simpa using Nat.mul_le_mul_right h hn)
  have hupper : T<N*(N^j*h) := by
    convert hjhi using 1 <;> rw [pow_succ] <;> ring
  have hrem' := hrem (N^j*h) T hbase hjlo hupper
  have hR : (T:ℝ)/h≤(N:ℝ)^(j+1) := by
    apply (div_le_iff₀ (by exact_mod_cast hhpos)).2
    exact_mod_cast hjhi.le
  have hRκ := Real.rpow_le_rpow (by positivity : 0≤(T:ℝ)/h) hR hκ.le
  have hpow : ((N:ℝ)^(j+1))^κ≤q^(j+1) := by
    rw [←Real.rpow_natCast_mul (by positivity : 0≤(N:ℝ)) (j+1),mul_comm,Real.rpow_mul_natCast (by positivity : 0≤(N:ℝ))]
    exact pow_le_pow_left₀ (by positivity : 0≤(N:ℝ)^κ) hκq _
  have hmul := mul_le_mul_of_nonneg_left hrem' (by positivity : 0≤q^(j+1))
  have hiter := mul_le_mul_of_nonneg_left (Hiter j) (by positivity : 0≤q*D)
  calc
    ((T:ℝ)/h)^κ*Z T ≤ q^(j+1)*Z T := mul_le_mul_of_nonneg_right (hRκ.trans hpow) (hZ T)
    _ ≤ q^(j+1)*(D*Z (N^j*h)) := hmul
    _ = q*D*(q^j*Z (N^j*h)) := by rw [pow_succ];ring
    _ ≤ q*D*Z h := hiter

/-- A sufficiently small explicit positive exponent works for any
integer block factor and any strict contraction. -/
theorem small_power (N : ℕ) (q : ℝ) (hN : 1<N) (hq : 1<q) :
    ∃ κ : ℝ,0<κ ∧ κ<1/4 ∧ (N:ℝ)^κ≤q := by
  have hN' : 1<(N:ℝ) := by exact_mod_cast hN
  have hlogN := Real.log_pos hN'
  have hlogq := Real.log_pos hq
  refine ⟨min (1/8) (Real.log q/Real.log N),lt_min (by norm_num) (div_pos hlogq hlogN),
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  rw [Real.rpow_def_of_pos (by positivity : 0<(N:ℝ))]
  apply le_trans _ (Real.exp_log (by linarith : 0<q)).le
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_left (min_le_right (1/8:ℝ) (Real.log q/Real.log N)) hlogN.le
  calc
    Real.log N * min (1/8) (Real.log q/Real.log N) ≤ Real.log N * (Real.log q/Real.log N) := he
    _ = Real.log q := by field_simp

#print axioms geometric_time_upper
#print axioms small_power
end KpzJumpAudit
