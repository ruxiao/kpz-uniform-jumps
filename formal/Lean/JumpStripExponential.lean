import JumpStripConditionB

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

def normalizedStartStrip (N T : ℕ) (μ : Measure ℝᵒᵈ) (b d K κ x0 z : ℝ) :
    Set (Site N → ℝᵒᵈ) :=
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  {ω | ∃ a : Segment N, ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
    ∃ t u : ℕ, t≤Seg.len a ∧ u≤Seg.len a ∧ Seg.endTime a≤T ∧
      x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+W ∧
      z<(prefixScore (Seg.env a ω) b d p (Seg.len a)-prefixScore (Seg.env a ω) b d p 0)/A+
        κ*|Seg.pathMoving a p v t-Seg.pathMoving a p v u|/W}

/-- ConditionB version of the starting-window part of (13.1), in
a padded finite iid square whose margins make all possible paths
and cells accessible. Constants are independent of T and the array. -/
theorem conditionB_startStrip_exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∃ r : ℕ,10≤r ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let η := (r:ℝ)^5
      let κ := η/(16*(8*(r:ℝ)^2+1))
      let rate := Real.log 100/(3*η)
      0<κ ∧ 0<rate ∧
      ∀ N T : ℕ, 0<T → ∀ x0 z : ℝ, 1≤z →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K;8*(r:ℝ)^2*W+2*W+2*T≤x0) →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K;x0+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
        (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
          (normalizedStartStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z)≤300*Real.exp (-rate*z) := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨r,hr,hdisc⟩ := conditionB_startStrip_discrete μ hμ d
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let η := (r:ℝ)^5
  let κ := η/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*η)
  have hη : 0<η := by unfold η;positivity
  have hκ : 0<κ := by unfold κ;positivity
  have hlog : 0<Real.log (100:ℝ) := Real.log_pos (by norm_num)
  have hrate : 0<rate := by unfold rate;positivity
  refine ⟨r,hr,hκ,hrate,?_⟩
  intro N T hT x0 z hz hlo hhi
  let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let H := η*A
  let R := 8*(r:ℝ)^2*W
  let M := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [← hμ.support];exact Measure.support_mem_ae
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hW : 1≤W := @timeWidth_pos T (μ : Measure ℝᵒᵈ) hd hμ' b d K hK
  have hW' : (1:ℝ)≤W := by exact_mod_cast hW
  have hW0 : (0:ℝ)<W := by linarith
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hH : 0<H := by positivity
  have hR : 0<R := by unfold R;positivity
  have hcoef : κ*A/(W:ℝ)≤H/(16*(R+1)) := by
    have hd0 : 0<16*(8*(r:ℝ)^2+1)*(W:ℝ) := by positivity
    have hd1 : 0<16*(R+1) := by positivity
    have he : κ*A/(W:ℝ)=H/(16*(8*(r:ℝ)^2+1)*(W:ℝ)) := by unfold κ H; rw [div_mul_eq_mul_div,div_div]
    rw [he]
    apply div_le_div_of_nonneg_left hH.le hd1
    unfold R
    nlinarith only [hW']
  change M.real (normalizedStartStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z)≤300*Real.exp (-rate*z)
  by_cases hs : z<3*η
  · have hsmall : -Real.log 100≤-rate*z := by
      unfold rate
      have h := (div_lt_iff₀ (by positivity : 0<3*η)).mpr (show z<1*(3*η) by simpa using hs)
      have h2 := mul_le_mul_of_nonneg_left h.le hlog.le
      have he : Real.log 100/(3*η)*z=Real.log 100*(z/(3*η)) := by ring
      rw [neg_mul,he]
      linarith only [h2]
    have hl : Real.exp (-Real.log 100)≤Real.exp (-rate*z) := Real.exp_le_exp.mpr hsmall
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<100)] at hl
    exact (measureReal_le_one (μ := M)).trans (by linarith only [hl])
  · have hs' : 3*η≤z := le_of_not_gt hs
    let L0 := ⌊z/(3*η)⌋₊
    have hL0 : 0<L0 := by
      have h : (1:ℝ)≤z/(3*η) := (le_div_iff₀ (by positivity : 0<3*η)).mpr (by linarith)
      exact Nat.le_floor h
    have hfloor := Nat.floor_le (show 0≤z/(3*η) by positivity)
    have hfloor' := Nat.lt_floor_add_one (z/(3*η))
    change (L0:ℝ)≤z/(3*η) at hfloor
    change z/(3*η)<(L0:ℝ)+1 at hfloor'
    have hscore : 3*H*L0≤z*A := by
      have h := (le_div_iff₀ (by positivity : 0<3*η)).mp hfloor
      have hh := mul_le_mul_of_nonneg_right h hA.le
      unfold H
      nlinarith only [hh]
    have hsub : normalizedStartStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z⊆
        startStripExcess N T (r^2) (μ : Measure ℝᵒᵈ) b d K η x0 L0 := by
      rintro x ⟨a,p,t,u,ht,hu,hT',hx0,hx1,hex⟩
      refine ⟨a,p,t,u,ht,hu,hT',hx0,hx1,?_⟩
      let s := prefixScore (Seg.env a x) b d p (Seg.len a)-prefixScore (Seg.env a x) b d p 0
      let D := |Seg.pathMoving a p ((preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T) t-
        Seg.pathMoving a p ((preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T) u|
      change z<s/A+κ*D/W at hex
      push_cast
      change 3*H*L0<s+(H/(16*(R+1)))*D
      have hh := mul_lt_mul_of_pos_right hex hA
      have he : (s/A+κ*D/W)*A=s+(κ*A/W)*D := by field_simp <;> ring
      rw [he] at hh
      have hcoef' := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _ : 0≤D)
      linarith only [hscore,hh,hcoef']
    have hp := (measureReal_mono (μ := M) hsub).trans (hdisc N T hT x0 L0 hL0 hlo hhi)
    have he : (1/100:ℝ)^L0=Real.exp (-(L0:ℝ)*Real.log 100) := by
      rw [show -(L0:ℝ)*Real.log 100= (L0:ℝ)*(-Real.log 100) by ring,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<100)]
      norm_num
    rw [he] at hp
    have hf : -(L0:ℝ)*Real.log 100≤Real.log 100-rate*z := by
      unfold rate
      have h := mul_le_mul_of_nonneg_right hfloor'.le hlog.le
      calc
        _ = Real.log 100-(L0+1:ℝ)*Real.log 100 := by ring
        _ ≤ Real.log 100-(z/(3*η))*Real.log 100 := by linarith only [h]
        _ = _ := by ring
    have hb := Real.exp_le_exp.mpr hf
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<100)] at hb
    have heq : (100:ℝ)/Real.exp (rate*z)=100*Real.exp (-rate*z) := by rw [neg_mul,Real.exp_neg,div_eq_mul_inv]
    rw [heq] at hb
    exact hp.trans (by linarith only [hb])

#print axioms conditionB_startStrip_exponential
end KpzJumpAudit.FiniteLPP
