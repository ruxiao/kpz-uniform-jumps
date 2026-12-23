import JumpBadL1

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KpzJumpAudit

/-- Two L1 approximation estimates for a floored restricted variable X
and a centered comparison J. The good event has X=V and |J-V|≤O.
Outside it, control via L2 and the actual bad-event probability. -/
theorem tube_error_L1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V J X O : Ω → ℝ) (E : Set Ω) (hE : MeasurableSet E)
    (L M : ℝ) (hL : 0≤ L) (hM : 0≤M)
    (hV : eLpNorm V 2 P≤ENNReal.ofReal M) (hJ : eLpNorm J 2 P≤ENNReal.ofReal M)
    (hmX : Measurable X) (hiO : Integrable O P) (hO : ∀ s,0≤O s)
    (hfloor : ∀ s,-L≤X s ∧ X s≤max (-L) (V s))
    (hgood : ∀ s,s∉E → X s=V s ∧ |J s-V s|≤O s) :
    Integrable X P ∧
    (∫ s,|V s-X s| ∂P)≤2*M*Real.sqrt (P.real E)+L*P.real E ∧
    (∫ s,|J s-X s| ∂P)≤(∫ s,O s ∂P)+2*M*Real.sqrt (P.real E)+L*P.real E := by
  have hLV : MemLp V 2 P := hV.trans_lt ENNReal.ofReal_lt_top
  have hLJ : MemLp J 2 P := hJ.trans_lt ENNReal.ofReal_lt_top
  have hiV := hLV.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hiJ := hLJ.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hXabs (s : Ω) : |X s|≤ L+|V s| := by
    rw [abs_le]
    refine ⟨by linarith only [(hfloor s).1,abs_nonneg (V s)],(hfloor s).2.trans ?_⟩
    exact max_le (by linarith only [hL,abs_nonneg (V s)]) (by linarith only [le_abs_self (V s),hL])
  have hiX : Integrable X P := ((integrable_const L).add hiV.abs).mono' hmX.aestronglyMeasurable
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hXabs s)
  let U := E.indicator fun s=>|V s|
  let W := E.indicator fun s=>|J s|
  let B := E.indicator fun _=>L
  have hU := indicator_abs_L1 P V E hE M hM hV
  have hW := indicator_abs_L1 P J E hE M hM hJ
  have hB : (∫ s,B s ∂P)=L*P.real E := by
    unfold B
    rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm]
  have hiU : Integrable U P := hiV.abs.indicator hE
  have hiW : Integrable W P := hiJ.abs.indicator hE
  have hiB : Integrable B P := (integrable_const L).indicator hE
  have hVb (s : Ω) : |V s-X s|≤2*U s+B s := by
    by_cases he : s∈E
    · simp only [U,B,indicator_of_mem he]
      linarith only [abs_sub (V s) (X s),hXabs s]
    · simp only [U,B,indicator_of_notMem he,mul_zero,add_zero,(hgood s he).1,sub_self,abs_zero,le_refl]
  have hJb (s : Ω) : |J s-X s|≤O s+U s+W s+B s := by
    by_cases he : s∈E
    · simp only [U,W,B,indicator_of_mem he]
      linarith only [abs_sub (J s) (X s),hXabs s,hO s]
    · simp only [U,W,B,indicator_of_notMem he,add_zero,(hgood s he).1]
      exact (hgood s he).2
  have hVI := integral_mono (hiV.sub hiX).abs ((hiU.const_mul 2).add hiB) hVb
  have hJI := integral_mono (hiJ.sub hiX).abs (((hiO.add hiU).add hiW).add hiB) hJb
  have hVsum := integral_add (hiU.const_mul 2) hiB
  rw [integral_const_mul] at hVsum
  have hJsum := integral_add ((hiO.add hiU).add hiW) hiB
  simp only [Pi.add_apply] at hJsum
  have hJsum2 := integral_add (hiO.add hiU) hiW
  simp only [Pi.add_apply] at hJsum2
  rw [hJsum2,integral_add hiO hiU] at hJsum
  change (∫ s,|V s-X s| ∂P)≤∫ s,2*U s+B s ∂P at hVI
  change (∫ s,|J s-X s| ∂P)≤∫ s,O s+U s+W s+B s ∂P at hJI
  change (∫ s,2*U s+B s ∂P)=_ at hVsum
  change (∫ s,O s+U s+W s+B s ∂P)=_ at hJsum
  have hVfinal := hVI.trans_eq hVsum
  have hJfinal := hJI.trans_eq hJsum
  change (∫ s,U s ∂P)≤_ at hU
  change (∫ s,W s ∂P)≤_ at hW
  exact ⟨hiX,by linarith only [hVfinal,hU,hB],by linarith only [hJfinal,hU,hW,hB]⟩

#print axioms tube_error_L1
end KpzJumpAudit
