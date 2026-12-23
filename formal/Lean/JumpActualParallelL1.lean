import JumpActualTubeError

noncomputable section
open MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- Actual independent parallel-tube comparison at two padded terminal
stations. In particular the right side tends to zero after dividing
by A when W/A²→0, by taking z fixed then z→∞. -/
theorem terminal_parallel_L1 {ν : ProbabilityMeasure State}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (hν : RecoveringLaw (iidLaw μ) ν)
    {N T t h j j' : ℕ} (ht : t+h≤N) (ht2 : t+2*h≤N) (hj : h≤ j) (hj' : h≤ j') (hp : j+h≤N) (hp' : j'+h≤N)
    (hT : 0<T) (hh : h≤T)
    (p q K κ c C B z : ℝ) (hK : 3≤K) (hκ : 0<κ) (hc : 0<c) (hC : 0≤C) (hB : 0≤B) (hz : 1≤z)
    (hm : ∀ x : LPP.Site,∀ k : ℕ,eLpNorm (centeredMax p q x (1,-1) k) 2 (ν : Measure State)≤
       ENNReal.ofReal (2*B*√(k:ℝ)))
    (hi : ∀ x,Integrable (fromZero x) (ν : Measure State))
    (he : ∀ x y : LPP.Site, (∫ s,increment s x y ∂(ν : Measure State)) = p*(y-x).1+q*(y-x).2)
    (hTail : ∀ a≥1,(ν : Measure State).real (terminalBad (T:=T) ht hj hp (μ : Measure ℝᵒᵈ) p q K κ a)≤C*exp (-c*√a))
    (hTail' : ∀ a≥1,(ν : Measure State).real (terminalBad (T:=T) ht hj' hp' (μ : Measure ℝᵒᵈ) p q K κ a)≤C*exp (-c*√a)) :
    let A := timeScale T (μ : Measure ℝᵒᵈ) q (p-q)
    let W := timeWidth T (μ : Measure ℝᵒᵈ) q (p-q) K
    let R := (6*z/κ+1)*W
    let M := squareTailConstant c (max 1 C)*(2+κ/2)*A
    let e := C*exp (-c*√z)
    2*R < |(j:ℝ)-j'| →
    (∫ s,|terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) false s| ∂(ν : Measure State))≤
      4*(2*M*√e+z*A*e)+6*B*√(⌈R+2*W⌉₊:ℝ)+4*B*√(((j:ℤ)-j').natAbs:ℝ) := by
  dsimp only
  intro hsep
  let A := timeScale T (μ : Measure ℝᵒᵈ) q (p-q)
  let W := timeWidth T (μ : Measure ℝᵒᵈ) q (p-q) K
  let v := (preferredPos T (μ : Measure ℝᵒᵈ) q (p-q):ℝ)/T
  let R := (6*z/κ+1)*W
  let M := squareTailConstant c (max 1 C)*(2+κ/2)*A
  let e := C*exp (-c*√z)
  let V := terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) false
  let J := terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) true
  let J' := terminalMaxScore ht hj' hp' p q (μ : Measure ℝᵒᵈ) true
  let X := fun s => terminalTubeValue ht hj hp q (p-q) v R (-z*A) (fromStationary N s)
  let Y := fun s => terminalTubeValue ht hj' hp' q (p-q) v R (-z*A) (fromStationary N s)
  obtain ⟨hiX,hVX,hJX⟩ := actual_tube_errors μ hμ hν ht hj hp hT hh p q K κ c C B z hK hκ hc hC hB hz hm hTail
  obtain ⟨hiY,hVY,hJY⟩ := actual_tube_errors μ hμ hν ht hj' hp' hT hh p q K κ c C B z hK hκ hc hC hB hz hm hTail'
  obtain ⟨hind,hid⟩ := stationary_parallel_tubes μ hν N t h j j' ht ht2 hj hj' hp hp' q (p-q) v R (-z*A) hsep
  have hLpV : MemLp V 2 (ν : Measure State) :=
    (terminal_max_second_moment ht hj hp (μ : Measure ℝᵒᵈ) p q K κ c C hκ.le hc hC hTail false).trans_lt ENNReal.ofReal_lt_top
  have hiV : Integrable V (ν : Measure State) := hLpV.integrable (by norm_num)
  have hLpJ : MemLp J 2 (ν : Measure State) :=
    (terminal_max_second_moment ht hj hp (μ : Measure ℝᵒᵈ) p q K κ c C hκ.le hc hC hTail true).trans_lt ENNReal.ofReal_lt_top
  have hiJ : Integrable J (ν : Measure State) := hLpJ.integrable (by norm_num)
  have hLpJ' : MemLp J' 2 (ν : Measure State) :=
    (terminal_max_second_moment ht hj' hp' (μ : Measure ℝᵒᵈ) p q K κ c C hκ.le hc hC hTail' true).trans_lt ENNReal.ofReal_lt_top
  have hiJ' : Integrable J' (ν : Measure State) := hLpJ'.integrable (by norm_num)
  have hmX : Measurable X := (terminalTubeValue_measurable ..).comp (stationary_weights_measurable N)
  have hmY : Measurable Y := (terminalTubeValue_measurable ..).comp (stationary_weights_measurable N)
  have hj0 := terminalJ_integral_zero μ hν ht hj hp p q hi he
  have hJJ := terminalJ_diff_L1 μ hν ht hj hj' hp hp' p q B hB hm hi
  have H := parallel_tube_L1 (ν : Measure State) V X Y J J' hiV hiX hiY hiJ hiJ' hmX hmY hind hid hj0
  have he1 : (∫ s,|X s-J s| ∂(ν : Measure State))≤2*B*√(⌈R+2*W⌉₊:ℝ)+2*M*√e+z*A*e := by
    change (∫ s,|J s-X s| ∂(ν : Measure State))≤_ at hJX
    simpa only [abs_sub_comm (X _) (J _)] using hJX
  have he2 : (∫ s,|Y s-J' s| ∂(ν : Measure State))≤2*B*√(⌈R+2*W⌉₊:ℝ)+2*M*√e+z*A*e := by
    change (∫ s,|J' s-Y s| ∂(ν : Measure State))≤_ at hJY
    simpa only [abs_sub_comm (Y _) (J' _)] using hJY
  change (∫ s,|V s-X s| ∂(ν : Measure State))≤2*M*√e+z*A*e at hVX
  change (∫ s,|J s-J' s| ∂(ν : Measure State))≤_ at hJJ
  change (∫ s,|V s| ∂(ν : Measure State))≤4*(2*M*√e+z*A*e)+6*B*√(⌈R+2*W⌉₊:ℝ)+4*B*√(((j:ℤ)-j').natAbs:ℝ)
  linarith only [H,hVX,he1,he2,hJJ]

#print axioms terminal_parallel_L1
end KpzJumpAudit.FiniteLPP
