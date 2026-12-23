import JumpEndpointAttachmentMean
noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Common strip parameters: no independently chosen existential witness. -/
theorem endpoint_attachment_mean_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (S : Set ℝ) (r : ℕ) (κ rate : ℝ)
    (hκ : 0<κ) (hrate : 0<rate)
    (hstart : ∀ d∈S, ∀ N T : ℕ, 0<T → ∀ x0 z : ℝ, 1≤z →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d ((r:ℝ)^4);8*(r:ℝ)^2*W+2*W+2*T≤x0) →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d ((r:ℝ)^4);x0+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
      (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
      (normalizedStartStrip N T (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d ((r:ℝ)^4) κ x0 z)≤300*Real.exp (-rate*z)) :
    ∃ C : ℝ,0<C ∧ ∀ d∈S,∀ T : ℕ,0<T → ∀ j : ℕ,
      let b := LPP.Landscape.intercept (simplex μ) d
          let K := (r:ℝ)^4
      let A := timeScale T (μ : Measure ℝᵒᵈ) b d
      j∈timeBand T (μ : Measure ℝᵒᵈ) b d K →
      ∃ y : Fin (T+1), y.val=j ∧ endpointNegMean T y (μ : Measure ℝᵒᵈ) b d≤C*A := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let K := (r:ℝ)^4
  let C₀ := 300*Real.exp rate
  let C := C₀/(rate/2)+K
  have hrp : 0<rate := hrate
  refine ⟨C,by unfold C C₀ K;positivity,?_⟩
  intro d hdS T hT j
  let b := LPP.Landscape.intercept (simplex μ) d
  specialize hstart d hdS
  dsimp only
  intro hj
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let P : Measure (Site T → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site T => (μ : Measure ℝᵒᵈ))
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Site T => (μ:Measure ℝᵒᵈ))))
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  obtain ⟨hjT,hcost⟩ := (mem_timeBand_iff T (μ : Measure ℝᵒᵈ) b d K j).mp hj
  let y : Fin (T+1) := ⟨j,by omega⟩
  refine ⟨y,rfl,?_⟩
  let S := fun ω => endpointScore y ω b d
  let X := fun ω => max 0 (S ω)/A
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hi : Integrable S P := @endpoint_integrable T y (μ : Measure ℝᵒᵈ) hd hμ' b d
  have hXp : Integrable (fun ω=>max 0 (S ω)) P := KpzJumpAudit.integrable_positive_part hi
  have hX : Integrable X P := hXp.div_const A
  have hU : ∀ t>0,P.real {ω | t≤X ω}≤C₀*Real.exp (-(rate/2)*t) := by
    intro t ht
    by_cases hsmall : t≤2
    · have he : 1≤Real.exp (rate-(rate/2)*t) := Real.one_le_exp (by nlinarith only [mul_nonneg hrp.le (show 0≤2-t by linarith)])
      unfold C₀
      rw [mul_assoc,←Real.exp_add]
      have hE : 1≤Real.exp (rate+ -(rate/2)*t) := by simpa only [sub_eq_add_neg,neg_mul] using he
      exact measureReal_le_one.trans (by linarith only [hE])
    · have hz : 1≤t/2 := by linarith
      have htail := endpoint_upper_from_strip μ d r κ rate hκ.le hstart T hT y (t/2) hz
      have he : {ω | t≤X ω} ⊆ {ω | (t/2)*A<S ω} := by
        intro ω hω
        have h1 : t*A≤max 0 (S ω) := (le_div_iff₀ hA).mp hω
        rcases le_max_iff.mp h1 with h|h
        · exfalso;exact (not_le_of_gt (mul_pos ht hA)) h
        · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (show t/2<t by linarith) hA) h
      refine (measureReal_mono he).trans (htail.trans ?_)
      unfold C₀
      rw [mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hrp])) (by norm_num)
  have hk := integral_exponential_bound hX (Filter.Eventually.of_forall fun ω=>div_nonneg (le_max_left _ _) hA.le) C₀ (rate/2) (by unfold C₀;positivity) (by positivity) hU
  change (∫ ω,max 0 (S ω)/A ∂P)≤C₀/(rate/2) at hk
  rw [integral_div] at hk
  have hh := (div_le_iff₀ hA).mp hk
  have hn := @endpoint_neg_integrable T y (μ : Measure ℝᵒᵈ) hd hμ' b d
  have hdiff : (∫ ω,max 0 (-S ω) ∂P)=(∫ ω,max 0 (S ω) ∂P)-(∫ ω,S ω ∂P) := by
    have he : (fun ω=>max 0 (-S ω))=fun ω=>max 0 (S ω)-S ω := by
      funext ω
      by_cases h : 0≤S ω
      · rw [max_eq_left (by linarith),max_eq_right h];ring
      · rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
    rw [he,integral_sub hXp hi]
  change endpointNegMean T y (μ : Measure ℝᵒᵈ) b d≤C*A
  change (∫ ω,max 0 (-S ω) ∂P)≤C*A
  rw [hdiff]
  rw [costNat_eq T j hjT (μ:Measure ℝᵒᵈ) b d] at hcost
  change -(∫ ω,S ω ∂P)≤K*A at hcost
  unfold C
  linarith only [hh,hcost]

#print axioms endpoint_attachment_mean_uniform
end KpzJumpAudit.FiniteLPP
