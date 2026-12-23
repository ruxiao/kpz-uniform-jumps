import JumpStripParams

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem conditionB_cell_parameters_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (D : ℝ) (hD : 0≤D) :
    ∃ r : ℕ, 10≤r ∧ ∀ d : ℝ,
      |LPP.Landscape.intercept (simplex μ) d|+|d|≤D →
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let η := (r:ℝ)^5
      1+|b|+|d|≤η ∧
      ∀ N T : ℕ, 0<T → ∀ z : ℤ,
        (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
          (indexedCellEvent N T (r^2) (μ : Measure ℝᵒᵈ) b d K η z)≤(1/10^12:ℝ) := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let C := Real.exp (1/2)*4*(23+D)
  have hC : 0≤C := by unfold C;positivity
  obtain ⟨r,hr,hs,hK,hη,hz⟩ := cell_parameters_small C (1/10^12) hC (by norm_num)
  refine ⟨r,hr,?_⟩
  intro d hbound
  let b := LPP.Landscape.intercept (simplex μ) d
  let C' := Real.exp (1/2)*4*(23+|b|+|d|)
  have hC'0 : 0≤C' := by unfold C';positivity
  have hCC : C'≤C := by
    unfold C' C
    exact mul_le_mul_of_nonneg_left (by linarith only [hbound] : 23+|b|+|d|≤23+D) (by positivity)
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hr1 : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
  have hC' : 1+|b|+|d|≤C := by
    have he : 1≤Real.exp (1/2:ℝ) := Real.one_le_exp (by norm_num)
    have hh := mul_le_mul_of_nonneg_right he (show 0≤4*(23+|b|+|d|) by positivity)
    have hh' : 1+|b|+|d|≤C' := by unfold C';nlinarith only [hh,abs_nonneg b,abs_nonneg d]
    exact hh'.trans hCC
  have hrC : C≤(r:ℝ) := by
    have hh := (div_lt_iff₀ hr0).mp hs
    norm_num at hh
    linarith only [hh,hC,hr0]
  have hr5 : (r:ℝ)≤(r:ℝ)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (by norm_num : 1≤5)
  refine ⟨hC'.trans (hrC.trans hr5),?_⟩
  intro N T hT z
  unfold indexedCellEvent
  dsimp only
  split
  · rename_i h
    have hq : 2≤r^2 := by have hh := Nat.pow_le_pow_left hr 2; norm_num at hh;omega
    have hp := conditionB_cellTest_bound N T (cellOffset (r^2) (timeWidth T (μ : Measure ℝᵒᵈ) b d ((r:ℝ)^4)) z).toNat
      (r^2) hT hq μ hμ d ((r:ℝ)^4) ((r:ℝ)^5) hK hη hz h.2
    have hn := cell_bound_numeric (r:ℝ) C' (by exact_mod_cast hr) hC'0
    refine (hp.trans_lt ?_).le
    push_cast
    exact hn.trans_lt ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hCC) (by norm_num : (0:ℝ)≤20000)) hr0.le).trans_lt hs)
  · change (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real (∅ : Set (Site N → ℝᵒᵈ))≤_
    exact (measureReal_empty (μ := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ)))).le.trans (by norm_num)

#print axioms conditionB_cell_parameters_bounded
end KpzJumpAudit.FiniteLPP
