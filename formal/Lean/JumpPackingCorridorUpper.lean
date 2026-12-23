import JumpSharedStrip

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem real_window_cover (x y w : ℝ) (m : ℕ) (hw : 0<w) (hm : 0<m)
    (hlo : x≤y) (hhi : y≤x+m*w) :
    ∃ j : Fin m,x+j.val*w≤y ∧ y≤x+(j.val+1)*w := by
  by_cases he : y=x+m*w
  · refine ⟨⟨m-1,by omega⟩,?_,?_⟩
    · rw [he]
      have h : ((m-1:ℕ):ℝ)≤m := by exact_mod_cast Nat.sub_le m 1
      exact add_le_add_right (mul_le_mul_of_nonneg_right h hw.le) _
    · have h : m-1+1=m := by omega
      rw [he]
      push_cast
      have h' : ((m-1:ℕ):ℝ)+1=m := by exact_mod_cast h
      rw [h']
  · let j := ⌊(y-x)/w⌋₊
    have hq : 0≤(y-x)/w := div_nonneg (sub_nonneg.mpr hlo) hw.le
    have hf : (j:ℝ)≤(y-x)/w := Nat.floor_le hq
    have hf' : (y-x)/w<(j:ℝ)+1 := Nat.lt_floor_add_one _
    have hj : j<m := by
      have H : (y-x)/w<m := (div_lt_iff₀ hw).2 (by linarith only [lt_of_le_of_ne hhi he])
      exact_mod_cast hf.trans_lt H
    refine ⟨⟨j,hj⟩,?_,?_⟩
    · have H := (le_div_iff₀ hw).1 hf
      linarith
    · have H := (div_lt_iff₀ hw).1 hf'
      linarith

/-- On a deterministic corridor, O(l) strip events control the upper
score of ALL subsegments, not a union over the lattice sites. -/
theorem corridor_start_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℝ) (r N T m : ℕ)
    (hs : SharedStripBound μ d r) (hT : 0<T) (hm : 0<m) (x z : ℝ) (hz : 1≤z) :
    let b := intercept (simplex μ) d
    let K := (r:ℝ)^4
    let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
    let A := timeScale T (μ:Measure ℝᵒᵈ) b d
    let v := (preferredPos T (μ:Measure ℝᵒᵈ) b d:ℝ)/T
    let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
    let rate := Real.log 100/(3*(r:ℝ)^5)
    ∀ (hW : 0<W)
      (hlo : 8*(r:ℝ)^2*W+2*W+2*T≤x)
      (hhi : x+m*W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W),
    (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
      {ω | ∃ a : Segment N, ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
         Seg.endTime a≤T ∧ x≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x+m*W ∧
         z*A<prefixScore (Seg.env a ω) b d p (Seg.len a)}≤m*300*Real.exp (-rate*z) := by
  dsimp only
  intro hW hlo hhi
  let b := intercept (simplex μ) d
  let K := (r:ℝ)^4
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let v := (preferredPos T (μ:Measure ℝᵒᵈ) b d:ℝ)/T
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  let P := Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))
  letI hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))))
  let E (j : Fin m) := normalizedStartStrip N T (μ:Measure ℝᵒᵈ) b d K κ (x+j.val*W) z
  have hA : 0<A := zero_lt_one.trans_le (timeScale_ge_one T _ b d)
  have hW' : 0<(W:ℝ) := by
    change 0<W at hW
    exact_mod_cast hW
  have hsub : {ω | ∃ a : Segment N, ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
      Seg.endTime a≤T ∧ x≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x+m*W ∧ z*A<prefixScore (Seg.env a ω) b d p (Seg.len a)}
      ⊆ ⋃ j∈(Finset.univ : Finset (Fin m)),E j := by
    rintro ω ⟨a,p,ht,hx,hx',hscore⟩
    obtain ⟨j,hj,hj'⟩ := real_window_cover x (Seg.pathMoving a p v 0) W m hW' hm hx hx'
    apply Set.mem_iUnion.mpr
    refine ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_univ j,?_⟩⟩
    refine ⟨a,p,0,0,by omega,by omega,ht,hj,?_,?_⟩
    · convert hj' using 1 <;> ring
    · simp only [sub_self,abs_zero,mul_zero,zero_div,add_zero,prefix_zero,sub_zero]
      exact (lt_div_iff₀ hA).2 hscore
  have hE (j : Fin m) (_ : j∈(Finset.univ : Finset (Fin m))) : P.real (E j)≤300*Real.exp (-rate*z) := by
    apply hs.2.2.2.1 N T hT (x+j.val*W) z hz
    · exact hlo.trans (le_add_of_nonneg_right (by positivity))
    · have hj : (j.val:ℝ)+1≤m := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      have hh := mul_le_mul_of_nonneg_right hj hW'.le
      nlinarith only [hhi,hh]
  apply (measureReal_mono (μ:=P) hsub (measure_ne_top P _)).trans
  calc
    _≤∑ j∈(Finset.univ : Finset (Fin m)),P.real (E j) := measureReal_biUnion_finset_le _ _
    _≤∑ _j∈(Finset.univ : Finset (Fin m)),300*Real.exp (-rate*z) := Finset.sum_le_sum hE
    _=_ := by simp [mul_assoc,rate]

#print axioms real_window_cover
#print axioms corridor_start_upper
end KpzJumpAudit.FiniteLPP
