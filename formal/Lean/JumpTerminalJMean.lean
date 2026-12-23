import JumpRayAt
import JumpTerminalMoments

noncomputable section
open MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem terminalJ_integral_zero {ν : ProbabilityMeasure State}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hν : RecoveringLaw (iidLaw μ) ν)
    {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hp : j+h≤N)
    (p q : ℝ) (hi : ∀ x,Integrable (fromZero x) (ν : Measure State))
    (he : ∀ x y : LPP.Site, (∫ s,increment s x y ∂(ν : Measure State)) =
      p*(y-x).1+q*(y-x).2) :
    (∫ s,terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) true s ∂(ν : Measure State))=0 := by
  have H : (fun s => terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) true s) =ᵐ[(ν : Measure State)]
      centered p q (reflectedAt (t+h) j) (reflectedAt t (j-preferredPos h (μ : Measure ℝᵒᵈ) q (p-q))) := by
    filter_upwards [hν.localRule] with s hs
    exact terminalMax_eq_centered ht hj hp p q (μ : Measure ℝᵒᵈ) s hs
  rw [integral_congr_ae H]
  exact integral_centered hi he _ _

/-- Comparing stationary maxima at two spatial translates costs only
two stationary increments. The two tube scores are not required to
have independent stationary inputs. -/
theorem terminalJ_diff_L1 {ν : ProbabilityMeasure State}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hν : RecoveringLaw (iidLaw μ) ν)
    {N t h j j' : ℕ} (ht : t+h≤N) (hj : h≤ j) (hj' : h≤ j') (hp : j+h≤N) (hp' : j'+h≤N)
    (p q B : ℝ) (hB : 0≤B)
    (hm : ∀ x : LPP.Site,∀ k : ℕ,eLpNorm (centeredMax p q x (1,-1) k) 2 (ν : Measure State)≤
      ENNReal.ofReal (2*B*√(k:ℝ)))
    (hi : ∀ x,Integrable (fromZero x) (ν : Measure State)) :
    (∫ s,|terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) true s-
      terminalMaxScore ht hj' hp' p q (μ : Measure ℝᵒᵈ) true s| ∂(ν : Measure State))≤4*B*√(((j:ℤ)-j').natAbs:ℝ) := by
  let c := preferredPos h (μ : Measure ℝᵒᵈ) q (p-q)
  let x := reflectedAt (t+h) j
  let x' := reflectedAt (t+h) j'
  let y := reflectedAt t (j-c)
  let y' := reflectedAt t (j'-c)
  let r := (j:ℤ)-j'
  have hx : x'=x+r • ((1:ℤ),(-1:ℤ)) := reflectedAt_diff _ _ _
  have hy : y'=y+r • ((1:ℤ),(-1:ℤ)) := by
    have hc := preferredPos_le h (μ : Measure ℝᵒᵈ) q (p-q)
    unfold y' y r
    rw [reflectedAt_diff t (j-c) (j'-c)]
    congr 2
    omega
  have H : (fun s => |terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) true s-
      terminalMaxScore ht hj' hp' p q (μ : Measure ℝᵒᵈ) true s|) =ᵐ[(ν : Measure State)]
      fun s => |centered p q x x' s-centered p q y y' s| := by
    filter_upwards [hν.localRule] with s hs
    rw [terminalMax_eq_centered ht hj hp p q (μ : Measure ℝᵒᵈ) s hs,
      terminalMax_eq_centered ht hj' hp' p q (μ : Measure ℝᵒᵈ) s hs]
    change |centered p q x y s-centered p q x' y' s|=_
    have H1 := centered_add p q s x x' y'
    have H2 := centered_add p q s x y y'
    congr 1
    linarith only [H1,H2]
  rw [integral_congr_ae H]
  have hbound : ∀ s,|centered p q x x' s-centered p q y y' s|≤
      |centered p q x x' s|+|centered p q y y' s| := fun s => abs_sub _ _
  have h1 := (integrable_centered hi p q x x').abs
  have h2 := (integrable_centered hi p q y y').abs
  have hI := (integral_mono ((integrable_centered hi p q x x').sub
    (integrable_centered hi p q y y')).abs (h1.add h2) hbound)
  simp only [Pi.add_apply,Pi.sub_apply] at hI
  rw [integral_add h1 h2] at hI
  rw [hx,hy] at hI ⊢
  have he1 := centered_antidiag_L1 p q B hB hm x r
  have he2 := centered_antidiag_L1 p q B hB hm y r
  unfold r at he1 he2 hI ⊢
  linarith only [hI,he1,he2]

#print axioms terminalJ_integral_zero
#print axioms terminalJ_diff_L1
end KpzJumpAudit.FiniteLPP
