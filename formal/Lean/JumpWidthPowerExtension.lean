import JumpGeometricLowerPower

noncomputable section
namespace KpzJumpAudit

/-- Extend the lower power estimate to bounded h with constants
independent of the family of widths. -/
theorem extend_width_lower (W : ℕ→ℝ) (H : ℕ) (c p : ℝ)
    (hH : 0<H) (hc : 0<c) (hp : 0≤p)
    (hW : ∀ n,0<n→1≤W n ∧ W n≤n+1)
    (hlarge : ∀ h T,H≤h→h≤T→c*((T:ℝ)/h)^p*W h≤W T) :
    ∀ h T : ℕ,0<h→h≤T→
      min 1 c/((H:ℝ)^p*(H+1))*((T:ℝ)/h)^p*W h≤W T := by
  intro h T hh hT
  have hTpos := hh.trans_le hT
  have hhr : (0:ℝ)<h := by exact_mod_cast hh
  have hTr : (0:ℝ)<T := by exact_mod_cast hTpos
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  have hHr1 : (1:ℝ)≤H := by exact_mod_cast hH
  have hHpow : 1≤(H:ℝ)^p := by simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) hHr1 hp
  let C := min 1 c/((H:ℝ)^p*(H+1))
  have hC : 0<C := div_pos (lt_min zero_lt_one hc) (by positivity)
  have hcH : C≤c := by
    unfold C
    apply (div_le_iff₀ (by positivity : 0<(H:ℝ)^p*(H+1))).2
    have hprod : 1≤(H:ℝ)^p*(H+1) := by nlinarith only [hHpow,hHr1,mul_nonneg (sub_nonneg.mpr hHpow) (show 0≤(H:ℝ) by positivity)]
    calc min 1 c≤c := min_le_right _ _
      _=c*1 := by ring
      _≤_ := mul_le_mul_of_nonneg_left hprod hc.le
  change C*((T:ℝ)/h)^p*W h≤W T
  by_cases hbig : H≤h
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcH (by positivity)) (by linarith [(hW h hh).1])).trans (hlarge h T hbig hT)
  · have hhH : (h:ℝ)≤H := by exact_mod_cast (show h≤H by omega)
    have hWh : W h≤(H:ℝ)+1 := (hW h hh).2.trans (by linarith)
    have h1 : 1≤(h:ℝ) := by exact_mod_cast (show 1≤h by omega)
    have hRH : (T:ℝ)/h≤(T:ℝ) := (div_le_iff₀ hhr).2 (by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) hTr.le])
    have hRp := Real.rpow_le_rpow (by positivity : 0≤(T:ℝ)/h) hRH hp
    by_cases hTbig : H≤T
    · have hfact : (T:ℝ)^p=((T:ℝ)/H)^p*(H:ℝ)^p := by
        rw [←Real.mul_rpow (by positivity : 0≤(T:ℝ)/H) hHr.le]
        congr 1
        field_simp
      calc
        C*((T:ℝ)/h)^p*W h≤C*(T:ℝ)^p*(H+1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRp hC.le) hWh (by linarith [(hW h hh).1]) (by positivity)
        _=min 1 c*((T:ℝ)/H)^p := by rw [hfact];unfold C;field_simp <;> ring
        _≤c*((T:ℝ)/H)^p*1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _≤c*((T:ℝ)/H)^p*W H := mul_le_mul_of_nonneg_left (hW H hH).1 (by positivity)
        _≤W T := hlarge H T le_rfl hTbig
    · have hRsmall : (T:ℝ)/h≤H := hRH.trans (by exact_mod_cast (show T≤H by omega))
      have hsmall := Real.rpow_le_rpow (by positivity : 0≤(T:ℝ)/h) hRsmall hp
      calc
        C*((T:ℝ)/h)^p*W h≤C*(H:ℝ)^p*(H+1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsmall hC.le) hWh (by linarith [(hW h hh).1]) (by positivity)
        _=min 1 c := by unfold C;field_simp
        _≤1 := min_le_left _ _
        _≤W T := (hW T hTpos).1
#print axioms extend_width_lower
end KpzJumpAudit
