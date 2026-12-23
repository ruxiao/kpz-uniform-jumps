import JumpTubeGood
import LPP.Directional.LocationMoment

noncomputable section
open MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- The quantitative tail of the actual two terminal maxima implies a
uniform second moment with no assumption about the size of the array. -/
theorem terminal_max_second_moment {ν : ProbabilityMeasure State}
    {N T t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hp : j+h≤N)
    (μ : Measure ℝᵒᵈ) (p q K κ c C : ℝ) (hκ : 0≤κ) (hc : 0<c) (hC : 0≤C)
    (hTail : ∀ z≥1,(ν : Measure State).real (terminalBad (T:=T) ht hj hp μ p q K κ z)≤C*exp (-c*√z)) :
    ∀ u : Bool, eLpNorm (terminalMaxScore ht hj hp p q μ u) 2 (ν : Measure State)≤
      ENNReal.ofReal (squareTailConstant c (max 1 C)*(2+κ/2)*timeScale T μ q (p-q)) := by
  let A := timeScale T μ q (p-q)
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ q (p-q))
  let Mscale := (2+κ/2)*A
  have hMs : 0<Mscale := by unfold Mscale; positivity
  intro u
  let X := terminalMaxScore ht hj hp p q μ u
  have hmX : Measurable X := terminalMaxScore_measurable ht hj hp p q μ u
  have htail (n : ℕ) (hn : 0<n) : (ν : Measure State).real {s | (n:ℝ)^2*Mscale < |X s|}≤
      max 1 C*exp (-c*n) := by
    have hz : 1≤(n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
    have hsub : {s | (n:ℝ)^2*Mscale < |X s|} ⊆ terminalBad (T:=T) ht hj hp μ p q K κ ((n:ℝ)^2) := by
      intro s hs
      by_contra! hnot
      have H := not_not.mp hnot u
      have hlow : -((n:ℝ)^2)≤X s/A := H.1
      have hhi : X s/A≤2*(n:ℝ)^2+κ/2 := H.2.1
      have hlow' := (le_div_iff₀ hA).mp hlow
      have hhi' := (div_le_iff₀ hA).mp hhi
      have hp : (2*(n:ℝ)^2+κ/2)*A≤(n:ℝ)^2*Mscale := by
        unfold Mscale
        nlinarith only [mul_le_mul_of_nonneg_right hz (show 0≤κ/2*A by positivity)]
      have hp' : (n:ℝ)^2*A≤(n:ℝ)^2*Mscale := by
        unfold Mscale
        nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤(1+κ/2)*A by positivity)]
      change (n:ℝ)^2*Mscale < |X s| at hs
      exact (not_lt_of_ge (abs_le.mpr ⟨by linarith only [hlow',hp'],hhi'.trans hp⟩)) hs
    have H := (measureReal_mono hsub).trans (hTail ((n:ℝ)^2) hz)
    rw [Real.sqrt_sq (by positivity : 0≤(n:ℝ))] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  have H := eLpNorm_two_of_square_tail hmX hMs hc (le_max_left 1 C) htail
  simpa only [Mscale,mul_assoc] using H

/-- Actual directional increment L1 bound from the same stationary
maximal moment field. -/
theorem centered_antidiag_L1 {ν : ProbabilityMeasure State} (p q B : ℝ) (hB : 0≤B)
    (hm : ∀ x : LPP.Site,∀ k : ℕ,eLpNorm (centeredMax p q x (1,-1) k) 2 (ν : Measure State)≤
      ENNReal.ofReal (2*B*√(k:ℝ)))
    (x : LPP.Site) (i : ℤ) :
    (∫ s,|centered p q x (x+i • ((1:ℤ),(-1:ℤ))) s| ∂(ν : Measure State))≤
      2*B*√(i.natAbs:ℝ) := by
  let k := i.natAbs
  have hi : |i|≤(k:ℤ) := by rw [Int.abs_eq_natAbs]
  have hmax := hm x k
  have hmM := measurable_centeredMax p q x (1,-1) k
  have hLp : MemLp (centeredMax p q x (1,-1) k) 2 (ν : Measure State) :=
    hmax.trans_lt ENNReal.ofReal_lt_top
  have hI : Integrable (centeredMax p q x (1,-1) k) (ν : Measure State) := hLp.integrable (by norm_num)
  have hD := measurable_centered p q x (x+i • ((1:ℤ),(-1:ℤ)))
  have hD' : Integrable (fun s => |centered p q x (x+i • ((1:ℤ),(-1:ℤ))) s|) (ν : Measure State) :=
    hI.mono' (continuous_abs.measurable.comp hD).aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs,abs_abs]
      exact le_centeredMax p q x (1,-1) hi s)
  have H := integral_mono hD' hI (le_centeredMax p q x (1,-1) hi)
  have HH := integral_abs_le_of_eLpNorm_two hmM (by positivity : 0≤2*B*√(k:ℝ)) hmax
  have hEq : (fun s => |centeredMax p q x (1,-1) k s|)=centeredMax p q x (1,-1) k :=
    funext fun s => abs_of_nonneg (centeredMax_nonneg p q x (1,-1) k s)
  rw [hEq] at HH
  exact H.trans HH

#print axioms terminal_max_second_moment
#print axioms centered_antidiag_L1
end KpzJumpAudit.FiniteLPP
