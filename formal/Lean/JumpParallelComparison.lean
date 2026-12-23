import JumpIndependentJensen

noncomputable section
open MeasureTheory ProbabilityTheory
namespace KpzJumpAudit

/-- Independent parallel tubes and a centered stationary comparison
bound the L1 norm of the unrestricted free maximum. -/
theorem parallel_tube_L1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V X Y J J' : Ω → ℝ)
    (hv : Integrable V P) (hx : Integrable X P) (hy : Integrable Y P)
    (hj : Integrable J P) (hj' : Integrable J' P) (hmX : Measurable X) (hmY : Measurable Y)
    (hind : IndepFun X Y P) (hid : IdentDistrib X Y P P)
    (hJmean : (∫ s,J s ∂P)=0) :
    (∫ s,|V s| ∂P) ≤ (∫ s,|V s-X s| ∂P)+
      2*(∫ s,|X s-J s| ∂P)+(∫ s,|J s-J' s| ∂P)+(∫ s,|Y s-J' s| ∂P) := by
  let m := ∫ s,X s ∂P
  have h1 : |m|≤∫ s,|X s-J s| ∂P := by
    have H := norm_integral_le_integral_norm (μ:=P) (fun s => X s-J s)
    rw [integral_sub hx hj,hJmean,sub_zero] at H
    simpa only [Real.norm_eq_abs] using H
  have h2 := independent_copy_L1 P X Y hmX hmY hx hy hind hid
  have h3 : (∫ s,|X s-Y s| ∂P)≤
      (∫ s,|X s-J s| ∂P)+(∫ s,|J s-J' s| ∂P)+(∫ s,|Y s-J' s| ∂P) := by
    have hpt (s : Ω) : |X s-Y s|≤|X s-J s|+|J s-J' s|+|Y s-J' s| := by
      have H := abs_sub (X s) (Y s)
      have H1 := abs_sub (X s) (J s)
      have hh := abs_add_le (X s-J s) (J s-J' s)
      have hh' := abs_add_le (X s-J s+(J s-J' s)) (J' s-Y s)
      rw [show X s-J s+(J s-J' s)+(J' s-Y s)=X s-Y s by ring,abs_sub_comm (J' s) (Y s)] at hh'
      linarith only [hh,hh']
    have hA : Integrable (fun s => |X s-J s|) P := (hx.sub hj).abs
    have hB : Integrable (fun s => |J s-J' s|) P := (hj.sub hj').abs
    have hC : Integrable (fun s => |Y s-J' s|) P := (hy.sub hj').abs
    have H := integral_mono (hx.sub hy).abs ((hA.add hB).add hC) hpt
    change (∫ s,|X s-Y s| ∂P)≤∫ s,|X s-J s|+|J s-J' s|+|Y s-J' s| ∂P at H
    have Hout := integral_add (hA.add hB) hC
    simp only [Pi.add_apply] at Hout
    rw [integral_add hA hB] at Hout
    exact H.trans_eq Hout
  have h4 : (∫ s,|V s| ∂P)≤(∫ s,|V s-X s| ∂P)+(∫ s,|X s-m| ∂P)+|m| := by
    have hpt (s : Ω) : |V s|≤|V s-X s|+|X s-m|+|m| := by
      have H := abs_add_le (V s-X s) (X s-m)
      have HH := abs_add_le (V s-X s+(X s-m)) m
      rw [show V s-X s+(X s-m)+m=V s by ring] at HH
      linarith only [H,HH]
    have hA : Integrable (fun s => |V s-X s|) P := (hv.sub hx).abs
    have hB : Integrable (fun s => |X s-m|) P := (hx.sub (integrable_const m)).abs
    have H := integral_mono hv.abs ((hA.add hB).add (integrable_const |m|)) hpt
    change (∫ s,|V s| ∂P)≤∫ s,|V s-X s|+|X s-m|+|m| ∂P at H
    have Hout := integral_add (hA.add hB) (integrable_const (μ:=P) |m|)
    simp only [Pi.add_apply] at Hout
    rw [integral_add hA hB,integral_const,probReal_univ,one_smul] at Hout
    exact H.trans_eq Hout
  linarith only [h1,h2,h3,h4]

#print axioms parallel_tube_L1
end KpzJumpAudit
