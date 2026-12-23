import JumpTubeErrorL1
import JumpTubeInputOsc
import JumpTerminalJMean
import JumpParallelComparison

noncomputable section
open MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- Actual tube comparison at any single padded terminal, with both
error estimates derived from the stationary maximal moments and
the actual probability bound. -/
theorem actual_tube_errors {ν : ProbabilityMeasure State}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (hν : RecoveringLaw (iidLaw μ) ν)
    {N T t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hp : j+h≤N) (hT : 0<T) (hh : h≤T)
    (p q K κ c C B z : ℝ) (hK : 3≤K) (hκ : 0<κ) (hc : 0<c) (hC : 0≤C) (hB : 0≤B) (hz : 1≤z)
    (hm : ∀ x : LPP.Site,∀ k : ℕ,eLpNorm (centeredMax p q x (1,-1) k) 2 (ν : Measure State)≤
       ENNReal.ofReal (2*B*√(k:ℝ)))
    (hTail : ∀ a≥1,(ν : Measure State).real (terminalBad (T:=T) ht hj hp (μ : Measure ℝᵒᵈ) p q K κ a)≤
      C*exp (-c*√a)) :
    let A := timeScale T (μ : Measure ℝᵒᵈ) q (p-q)
    let W := timeWidth T (μ : Measure ℝᵒᵈ) q (p-q) K
    let v := (preferredPos T (μ : Measure ℝᵒᵈ) q (p-q):ℝ)/T
    let R := (6*z/κ+1)*W
    let M := squareTailConstant c (max 1 C)*(2+κ/2)*A
    let e := C*exp (-c*√z)
    let V := terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) false
    let J := terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) true
    let X := fun s => terminalTubeValue ht hj hp q (p-q) v R (-z*A) (fromStationary N s)
    Integrable X (ν : Measure State) ∧
    (∫ s,|V s-X s| ∂(ν : Measure State))≤2*M*√e+z*A*e ∧
    (∫ s,|J s-X s| ∂(ν : Measure State))≤2*B*√(⌈R+2*W⌉₊:ℝ)+2*M*√e+z*A*e := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let A := timeScale T (μ : Measure ℝᵒᵈ) q (p-q)
  let W := timeWidth T (μ : Measure ℝᵒᵈ) q (p-q) K
  let v := (preferredPos T (μ : Measure ℝᵒᵈ) q (p-q):ℝ)/T
  let R := (6*z/κ+1)*W
  let M := squareTailConstant c (max 1 C)*(2+κ/2)*A
  let e := C*exp (-c*√z)
  let V := terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) false
  let J := terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) true
  let X := fun s => terminalTubeValue ht hj hp q (p-q) v R (-z*A) (fromStationary N s)
  let E := terminalBad (T:=T) ht hj hp (μ : Measure ℝᵒᵈ) p q K κ z
  let k := ⌈R+2*W⌉₊
  let O := centeredMax p q (reflectedAt t (j-preferredPos h (μ : Measure ℝᵒᵈ) q (p-q))) (1,-1) k
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T (μ : Measure ℝᵒᵈ) q (p-q))
  have hM : 0≤M := by unfold M; exact mul_nonneg (mul_nonneg (squareTailConstant_nonneg ..) (by positivity)) hA.le
  have hz0 : 0≤z := by linarith
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have h2 := terminal_max_second_moment ht hj hp (μ : Measure ℝᵒᵈ) p q K κ c C hκ.le hc hC hTail
  have hO2 : eLpNorm O 2 (ν : Measure State)≤ENNReal.ofReal (2*B*√(k:ℝ)) := hm _ k
  have hOLp : MemLp O 2 (ν : Measure State) := hO2.trans_lt ENNReal.ofReal_lt_top
  have hOm : Measurable O := measurable_centeredMax ..
  have hO0 : ∀ s,0≤O s := centeredMax_nonneg p q _ _ _
  have hOI : (∫ s,O s ∂(ν : Measure State))≤2*B*√(k:ℝ) := by
    have H := integral_abs_le_of_eLpNorm_two hOm (by positivity : 0≤2*B*√(k:ℝ)) hO2
    have hEq : (fun s => |O s|)=O := funext fun s=>abs_of_nonneg (hO0 s)
    rwa [hEq] at H
  have hXm : Measurable X := (terminalTubeValue_measurable ..).comp (stationary_weights_measurable N)
  have hE : MeasurableSet E := terminalBad_measurable ..
  have hEp : (ν : Measure State).real E≤e := hTail z hz
  have hfloor (s : State) : -(z*A)≤X s ∧ X s≤max (-(z*A)) (V s) := by
    have H := terminalTubeValue_floor ht hj hp q (p-q) v R (-z*A) (fromStationary N s)
    have HH := terminalTube_le_max_floor ht hj hp p q v R (-z*A) (μ : Measure ℝᵒᵈ) s
    change -z*A≤X s at H
    change X s≤max (-z*A) (V s) at HH
    simpa only [neg_mul] using And.intro H HH
  have hgood (s : State) (hs : s∉E) : X s=V s ∧ |J s-V s|≤O s :=
    ⟨terminalTube_good_eq ht hj hp (μ : Measure ℝᵒᵈ) p q K κ z s hA hs,
      @terminalJ_V_good_diff N T t h j ht hj hp (μ : Measure ℝᵒᵈ) hd hμ' p q K κ z hK hT hh s hs⟩
  obtain ⟨hXi,hV,hJ⟩ := tube_error_L1 (ν : Measure State) V J X O E hE (z*A) M (by positivity) hM
    (h2 false) (h2 true) hXm (hOLp.integrable (by norm_num)) hO0 hfloor hgood
  have H1 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hEp) (show 0≤2*M by positivity)
  have H2 := mul_le_mul_of_nonneg_left hEp (show 0≤z*A by positivity)
  change Integrable X (ν : Measure State) ∧
    (∫ s,|V s-X s| ∂(ν : Measure State))≤2*M*√e+z*A*e ∧
    (∫ s,|J s-X s| ∂(ν : Measure State))≤2*B*√(k:ℝ)+2*M*√e+z*A*e
  exact ⟨hXi,by linarith only [hV,H1,H2],by linarith only [hJ,hOI,H1,H2]⟩

#print axioms actual_tube_errors
end KpzJumpAudit.FiniteLPP
