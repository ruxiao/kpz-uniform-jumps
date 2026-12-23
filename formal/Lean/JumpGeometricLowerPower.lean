import JumpGeometricTimePower

noncomputable section
namespace KpzJumpAudit

/-- Discrete scaling from one strict multiplicative expansion at
each geometric block and a uniform lower bound between blocks. -/
theorem geometric_time_lower (W : ℕ→ℝ) (N H : ℕ) (q d κ : ℝ)
    (hN : 1<N) (hH : 0<H) (hq : 1<q) (hd : 0<d)
    (hκ : 0<κ) (hκq : (N:ℝ)^κ≤q)
    (hW : ∀ n,0≤W n)
    (hstep : ∀ h,H≤h→q*W h≤W (N*h))
    (hrem : ∀ h T,H≤h→h≤T→d*W h≤W T) :
    ∀ h T,H≤h→h≤T→ (d/q)*((T:ℝ)/h)^κ*W h≤W T := by
  intro h T hh hT
  have hhpos : 0<h := hH.trans_le hh
  let j := Nat.log N (T/h)
  have hj₁ : N^j≤T/h := Nat.pow_log_le_self N (by
    have : 0<T/h := Nat.div_pos hT hhpos
    omega)
  have hj₂ : T/h<N^(j+1) := Nat.lt_pow_succ_log_self hN _
  have hjlo : N^j*h≤T := (Nat.le_div_iff_mul_le hhpos).mp hj₁
  have hjhi : T<N^(j+1)*h := (Nat.div_lt_iff_lt_mul hhpos).mp hj₂
  have Hiter (k : ℕ) : q^k*W h≤W (N^k*h) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : H≤N^k*h := hh.trans (by
        have hn : 1≤N^k := Nat.one_le_pow _ _ (by omega)
        simpa using Nat.mul_le_mul_right h hn)
      calc
        q^(k+1)*W h=q*(q^k*W h) := by rw [pow_succ];ring
        _ ≤ q*W (N^k*h) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ W (N*(N^k*h)) := hstep _ hk
        _ = W (N^(k+1)*h) := by congr 1;rw [pow_succ];ring
  have hbase : H≤N^j*h := hh.trans (by
    have hn : 1≤N^j := Nat.one_le_pow _ _ (by omega)
    simpa using Nat.mul_le_mul_right h hn)
  have hR : (T:ℝ)/h≤(N:ℝ)^(j+1) := by
    apply (div_le_iff₀ (by exact_mod_cast hhpos)).2
    exact_mod_cast hjhi.le
  have hRκ := Real.rpow_le_rpow (by positivity : 0≤(T:ℝ)/h) hR hκ.le
  have hpow : ((N:ℝ)^(j+1))^κ≤q^(j+1) := by
    rw [←Real.rpow_natCast_mul (by positivity : 0≤(N:ℝ)) (j+1),mul_comm,Real.rpow_mul_natCast (by positivity : 0≤(N:ℝ))]
    exact pow_le_pow_left₀ (by positivity : 0≤(N:ℝ)^κ) hκq _
  have hq0 : 0<q := by linarith
  calc
    d/q*((T:ℝ)/h)^κ*W h ≤ d/q*q^(j+1)*W h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRκ.trans hpow) (by positivity)) (hW h)
    _ = d*(q^j*W h) := by rw [pow_succ];field_simp
    _ ≤ d*W (N^j*h) := mul_le_mul_of_nonneg_left (Hiter j) hd.le
    _ ≤ W T := hrem _ _ hbase hjlo

/-- Extend a power upper bound from large h to every positive h.
The finite range is absorbed explicitly, not by assuming uniformity. -/
theorem extend_width_upper (W : ℕ→ℝ) (H : ℕ) (C p : ℝ)
    (hH : 0<H) (hC : 0<C) (hp : 0≤p)
    (hW : ∀ n,0<n→1≤W n ∧ W n≤n+1)
    (hlarge : ∀ h T,H≤h→h≤T→W T≤C*((T:ℝ)/h)^p*W h) :
    ∀ h T,0<h→h≤T→W T≤max 1 C*(H+1)*((T:ℝ)/h)^p*W h := by
  intro h T hh hT
  have hTpos := hh.trans_le hT
  have hhr : (0:ℝ)<h := by exact_mod_cast hh
  have hTr : (0:ℝ)<T := by exact_mod_cast hTpos
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  have hR : 1≤(T:ℝ)/h := (le_div_iff₀ hhr).2 (by rw [one_mul];exact_mod_cast hT)
  have hRp : 1≤((T:ℝ)/h)^p := by simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) hR hp
  have hH1 : 1≤(H:ℝ)+1 := by linarith
  have hWh := (hW h hh).1
  have hCmax : 0≤max 1 C := (zero_le_one.trans (le_max_left _ _))
  by_cases hbig : H≤h
  · have h := hlarge h T hbig hT
    have hc : C≤max 1 C*(H+1) := by
      calc C≤max 1 C := le_max_right _ _
        _=max 1 C*1 := by ring
        _≤max 1 C*(H+1) := mul_le_mul_of_nonneg_left hH1 hCmax
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by linarith))
  · by_cases hTbig : H≤T
    · have hhH : h≤H := by omega
      have hRR : (T:ℝ)/H≤(T:ℝ)/h := div_le_div_of_nonneg_left hTr.le hhr (by exact_mod_cast hhH)
      have hRpow := Real.rpow_le_rpow (by positivity : 0≤(T:ℝ)/H) hRR hp
      have hWmax := (hW H hH).2
      calc
        W T≤C*((T:ℝ)/H)^p*W H := hlarge H T le_rfl hTbig
        _≤max 1 C*((T:ℝ)/h)^p*(H+1) :=
          mul_le_mul (mul_le_mul (le_max_right _ _) hRpow (by positivity) hCmax) hWmax (by linarith [(hW H hH).1]) (by positivity)
        _=max 1 C*(H+1)*((T:ℝ)/h)^p*1 := by ring
        _≤_ := mul_le_mul_of_nonneg_left hWh (by positivity)
    · have hTsmall : (T:ℝ)+1≤H+1 := by exact_mod_cast (show T+1≤H+1 by omega)
      calc
        W T≤(T:ℝ)+1 := (hW T hTpos).2
        _≤(H:ℝ)+1 := hTsmall
        _≤max 1 C*(H+1)*((T:ℝ)/h)^p*W h := by
          have h1 := mul_le_mul_of_nonneg_right (le_max_left 1 C) (show 0≤(H:ℝ)+1 by positivity)
          have h2 := mul_le_mul_of_nonneg_left hRp (show 0≤max 1 C*(H+1) by positivity)
          have h3 := mul_le_mul_of_nonneg_left hWh (show 0≤max 1 C*(H+1)*((T:ℝ)/h)^p by positivity)
          nlinarith only [h1,h2,h3]

#print axioms geometric_time_lower
#print axioms extend_width_upper
end KpzJumpAudit
