import JumpFreeTube

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The finite padded estimate implies an actual unpadded free path bound.
The auxiliary square and origin can be chosen separately for every T. -/
theorem conditionB_freePathExcess (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∃ r : ℕ,10≤r ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
      let rate := Real.log 100/(3*(r:ℝ)^5)
      0<κ ∧ 0<rate ∧
      ∀ T : ℕ, 0<T → ∀ z : ℝ, 1≤z →
        (Measure.infinitePi (fun _ : Site T => (μ : Measure ℝᵒᵈ))).real
          (freePathExcess T (μ : Measure ℝᵒᵈ) b d K κ z)≤300*Real.exp (-rate*z) := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨r,hr,hκ,hrate,hstrip⟩ := conditionB_startStrip_exponential μ hμ d
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  refine ⟨r,hr,hκ,hrate,?_⟩
  intro T hT z hz
  let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  obtain ⟨x,hx⟩ := exists_nat_ge (8*(r:ℝ)^2*W+2*W+2*T)
  obtain ⟨N,hN⟩ := exists_nat_ge ((x:ℝ)+3*T+16*(r:ℝ)^2*W+W)
  have htx : x+T ≤ N := by
    have H : (x:ℝ)+T≤N := by
      have hnn : 0≤16*(r:ℝ)^2*W+(W:ℝ) := by positivity
      linarith only [hN,hnn,show (0:ℝ)≤T by positivity]
    exact_mod_cast H
  have ht : T≤N := by omega
  refine (@freePathExcess_le_padded T N x (μ : Measure ℝᵒᵈ) hdual b d K κ z ht htx).trans
    (hstrip N T hT x z hz hx ?_)
  change (x:ℝ)+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W
  linarith only [hN]

theorem freeScore_upper_subset_excess (T : ℕ) (μ : Measure ℝᵒᵈ)
    (b d K κ z : ℝ) (hκ : 0≤κ) :
    {ω | z < freeScore T ω b d / timeScale T μ b d} ⊆
      freePathExcess T μ b d K κ z := by
  intro ω hω
  obtain ⟨y,hy⟩ := freeScore_attained T ω b d
  obtain ⟨p,hp⟩ := endpointScore_attained y ω b d
  refine ⟨y,p,0,?_⟩
  have hterm : 0≤κ*|((vertex p (0:Fin (T+1)).val).2.val:ℝ)-
    (preferredPos T μ b d:ℝ)/T*(0:Fin (T+1)).val|/timeWidth T μ b d K := by positivity
  change z < freeScore T ω b d/timeScale T μ b d at hω
  rw [hy,hp] at hω
  linarith only [hω,hterm]

/-- On the good strip event, a path with score at least -zA cannot leave
the deterministic tube of radius 2zW/κ around the preferred straight line. -/
theorem good_freePathExcess_tube {T : ℕ} (μ : Measure ℝᵒᵈ)
    (b d K κ z : ℝ) (hκ : 0<κ) (hW : 0<timeWidth T μ b d K)
    (ω : Site T → ℝᵒᵈ) (hgood : ω ∉ freePathExcess T μ b d K κ z)
    (y : Fin (T+1)) (p : Path T y)
    (hp : -z≤prefixScore ω b d p T/timeScale T μ b d)
    (t : Fin (T+1)) :
    |((vertex p t.val).2.val:ℝ)-(preferredPos T μ b d:ℝ)/T*t.val|
      ≤ 2*z*(timeWidth T μ b d K:ℝ)/κ := by
  let D := |((vertex p t.val).2.val:ℝ)-(preferredPos T μ b d:ℝ)/T*t.val|
  let W : ℝ := timeWidth T μ b d K
  have hWp : 0<W := by unfold W;exact_mod_cast hW
  have H : prefixScore ω b d p T/timeScale T μ b d+κ*D/W≤z := by
    by_contra! h
    exact hgood ⟨y,p,t,h⟩
  have h1 : κ*D/W≤2*z := by linarith only [hp,H]
  have h2 := (div_le_iff₀ hWp).mp h1
  change D≤2*z*W/κ
  apply (le_div_iff₀ hκ).mpr
  simpa only [mul_comm D κ] using h2

#print axioms conditionB_freePathExcess
#print axioms good_freePathExcess_tube
end KpzJumpAudit.FiniteLPP
