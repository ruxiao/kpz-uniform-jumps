import JumpFarUnion

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit.FiniteLPP

def farLeftUnion (n : ℕ) (f : Fin (n+1)) (b d u : ℝ) : Set (Site n → ℝᵒᵈ) :=
  {x | ∃ e : Fin (n+1), e.val ≤ f.val ∧ -u ≤ endpointScore e x b d}

theorem farLeftUnion_measurable (n : ℕ) (f : Fin (n+1)) (b d u : ℝ) :
    MeasurableSet (farLeftUnion n f b d u) := by
  have he : farLeftUnion n f b d u = ⋃ e : Fin (n+1), ⋃ (_ : e.val≤f.val),
      {x | -u ≤ endpointScore e x b d} := by ext x; simp [farLeftUnion]
  rw [he]
  exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (endpoint_score_measurable e b d)

/-- Left side of the far-terminal comparison. Avoid reflection of the
supporting plane or possible ties among preferred endpoints: shift
the actual tested start to the right of the preferred competitor. -/
theorem farLeftUnion_to_fixed_endpoint (n : ℕ) (f c : Fin (n+1)) (hfc : f.val ≤ c.val)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d A u r : ℝ) (hA : 0 < A) (hr : 0 < r)
    (hpreferred : endpointNegMean n c μ b d ≤ A)
    (hfree : (∫ x, max 0 (freeScore n x b d) ∂Measure.infinitePi (fun _ : Site n => μ)) ≤ A)
    (hfar : r ≤ (Measure.infinitePi (fun _ : Site n => μ)).real (farLeftUnion n f b d u)) :
    r/4 ≤ (Measure.infinitePi (fun _ : Site n => μ)).real
      (highEndpoint f b d (u+2*A+4*A/r)) := by
  let M := Measure.infinitePi (fun _ : Site (n+n) => μ)
  let a : Fin (n+1) := ⟨c.val-f.val,by omega⟩
  let E := (wideEnv n a) ⁻¹' (farLeftUnion n f b d u)
  let B : Set (Site (n+n) → ℝᵒᵈ) := {x | -(2*A) ≤ wideEndpoint n 0 c x b d}
  let G : Set (Site (n+n) → ℝᵒᵈ) := {x | 4*A/r < freeScore n (wideEnv n 0 x) b d}
  let V : Set (Site (n+n) → ℝᵒᵈ) := {x | -(u+2*A+4*A/r) ≤ wideEndpoint n a c x b d}
  have hmE : MeasurableSet E :=
    (farLeftUnion_measurable n f b d u).preimage (wideEnv_law n a μ).measurable
  have hfar' : r ≤ M.real E := by
    change r ≤ M.real ((wideEnv n a) ⁻¹' farLeftUnion n f b d u)
    rwa [(wideEnv_law n a μ).measureReal_preimage (farLeftUnion_measurable n f b d u).nullMeasurableSet]
  have hmB : MeasurableSet B := measurableSet_le measurable_const (wideEndpoint_measurable n 0 c b d)
  have hlE : IsLowerSet E := by
    intro x x' hx hx'
    obtain ⟨e,he,hs⟩ := hx'
    exact ⟨e,he,hs.trans (endpointScore_antitone e b d (fun v => hx (translateSite (n+n) 0 a.val n (by omega) (by omega) v)))⟩
  have hlB : IsLowerSet B := by
    intro x x' hx hx'
    exact hx'.trans (wideEndpoint_antitone n 0 c b d hx)
  have hH := harris_lower_realProduct μ hlE hlB hmE hmB
  have hB : (1/2:ℝ) ≤ M.real B := by
    have h := preferred_half_of_mean c μ hμ b d A hA hpreferred
    let U : Set (Site n → ℝᵒᵈ) := {x | -(2*A) ≤ endpointScore c x b d}
    have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable _ b d)
    have hpos : (⟨c.val-(0 : Fin (n+1)).val,by omega⟩ : Fin (n+1))=c := Fin.ext (by simp)
    have he : B = (wideEnv n 0) ⁻¹' U := by
      ext x; change -(2*A) ≤ wideEndpoint n 0 c x b d ↔ -(2*A) ≤ endpointScore c (wideEnv n 0 x) b d
      simp [wideEndpoint,hpos]
    rw [he,(wideEnv_law n 0 μ).measureReal_preimage hmU.nullMeasurableSet]
    exact h
  have hG : M.real G ≤ r/4 := by
    have hpos : 0 < 4*A/r := by positivity
    have h := free_high_of_mean n μ hμ b d (4*A/r) A hpos hfree
    let U := freeHigh (n := n) b d (4*A/r)
    have hmU : MeasurableSet U := by
      have he : U = {x | 4*A/r < freeScore n x b d} := by ext x; exact freeHigh_iff x b d _
      rw [he]
      exact measurableSet_lt measurable_const (freeScore_measurable n b d)
    have he : G = (wideEnv n 0) ⁻¹' U := by ext x; exact (freeHigh_iff (wideEnv n 0 x) b d _).symm
    rw [he,(wideEnv_law n 0 μ).measureReal_preimage hmU.nullMeasurableSet]
    exact h.trans_eq (by field_simp)
  have hsub : E ∩ B ⊆ G ∪ V := by
    rintro x ⟨hx,hb⟩
    by_cases hg : x ∈ G
    · exact Or.inl hg
    · obtain ⟨j,hj,hscore⟩ := hx
      let e : Fin (n+1) := ⟨a.val+j.val,by dsimp [a];omega⟩
      have hae : a.val ≤ e.val := by dsimp [e];omega
      have hec : e.val ≤ c.val := by dsimp [e,a];omega
      have hm := wide_monge n a c e hae hec x b d
      have hfree' : wideEndpoint n 0 e x b d ≤ freeScore n (wideEnv n 0 x) b d := freeScore_ge_endpoint _ _ b d
      have hg' : freeScore n (wideEnv n 0 x) b d ≤ 4*A/r := le_of_not_gt hg
      have hb' : -(2*A) ≤ wideEndpoint n 0 c x b d := hb
      have hscore' : -u≤wideEndpoint n a e x b d := by
        have he : (⟨e.val-a.val,by omega⟩ : Fin (n+1))=j := Fin.ext (by dsimp [e];omega)
        simpa [wideEndpoint,he] using hscore
      have hv : -(u+2*A+4*A/r) ≤ wideEndpoint n a c x b d := by linarith only [hm,hfree',hg',hb',hscore']
      exact Or.inr hv
  have hM : r/2 ≤ M.real (E ∩ B) := by
    change M.real E*M.real B ≤ M.real (E ∩ B) at hH
    have h1 := mul_le_mul hfar' hB (by norm_num : 0 ≤ (1/2:ℝ)) (measureReal_nonneg (μ := M) (s := E))
    linarith only [h1.trans hH]
  have hV : r/4 ≤ M.real V := by
    have h := (measureReal_mono (μ := M) hsub).trans (measureReal_union_le ..)
    linarith only [hM,hG,h]
  let U := highEndpoint f b d (u+2*A+4*A/r)
  have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable f b d)
  have he : V = (wideEnv n a) ⁻¹' U := by
    ext x
    change -(u+2*A+4*A/r) ≤ wideEndpoint n a c x b d ↔
      -(u+2*A+4*A/r) ≤ endpointScore f (wideEnv n a x) b d
    have h : (⟨c.val-a.val,by omega⟩ : Fin (n+1))=f := Fin.ext (by dsimp [a];omega)
    simp [wideEndpoint,h]
  rwa [he,(wideEnv_law n a μ).measureReal_preimage hmU.nullMeasurableSet] at hV

#print axioms farLeftUnion_to_fixed_endpoint
open LPP.Shape
theorem conditionB_farLeftUnion_probability {n : ℕ} (f : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d η D K : ℝ) (hη : 0 ≤ η) (hD : 1 ≤ D) (hK : 1 < K)
    (hfar : let b := LPP.Landscape.intercept (simplex μ) d
      D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ) ≤
        (preferredPos n (μ : Measure ℝᵒᵈ) b d:ℝ)-f.val) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    let C := Real.exp (1/2)*4*(23+|b|+|d|)
    (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real (farLeftUnion n f b d (η*A)) ≤
      2*(C*(4*η+8))/((K-1)*D)+Real.sqrt (64*C/((K-1)*D)) := by
  let hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only at hfar ⊢
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale n (μ : Measure ℝᵒᵈ) b d
  let C := Real.exp (1/2)*4*(23+|b|+|d|)
  let W := timeWidth n (μ : Measure ℝᵒᵈ) b d K
  let c := preferredPos n (μ : Measure ℝᵒᵈ) b d
  let M : Measure (Site n → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))
  let r := M.real (farLeftUnion n f b d (η*A))
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ), 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1 := by
    change ∀ᵐ w ∂μ, w ∈ Icc (0:ℝ) 1
    rw [← hμ.support]
    exact Measure.support_mem_ae
  have hfree : freeMean n (μ : Measure ℝᵒᵈ) b d ≤ 0 := by
    have h := freeMean_nonpositive_stationary μ hμ (label μ d) (mean_lt_label hμ d) n
    rw [show label μ d-price μ (label μ d)=d from slope_label hμ d,price_label hμ d] at h
    exact h
  have hA : 0 < A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one n _ b d)
  have hW : 0 < W := @timeWidth_pos n (μ : Measure ℝᵒᵈ) hdual hμ' b d K hK.le
  have hW' : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  have hC : 0 < C := by unfold C;positivity
  have hfar' : D*(W:ℝ) ≤ (c:ℝ)-f.val := hfar
  have hWD : (W:ℝ) ≤ D*(W:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right hD hW'.le]
  have hcf : f.val+W ≤ c := by
    exact_mod_cast (show (f.val:ℝ)+(W:ℝ) ≤ c by linarith)
  have hfc : f.val ≤ c := by omega
  have hpreferred : endpointNegMean n (preferredY n (μ : Measure ℝᵒᵈ) b d) (μ : Measure ℝᵒᵈ) b d ≤ A := by
    have h := preferred_le_timeScale_sub n n le_rfl (μ : Measure ℝᵒᵈ) b d
    exact (preferredY_spec n (μ : Measure ℝᵒᵈ) b d).le.trans (h.trans (by linarith))
  have hfree' := @timeScale_free_pos n (μ : Measure ℝᵒᵈ) hdual hμ' b d hfree
  have hr0 : 0 ≤ r := measureReal_nonneg
  change r ≤ _
  rcases eq_or_lt_of_le hr0 with hrz | hr
  · rw [← hrz]
    positivity
  · have hfixed := @farLeftUnion_to_fixed_endpoint n f (preferredY n (μ : Measure ℝᵒᵈ) b d) hfc (μ : Measure ℝᵒᵈ) hdual hμ' b d A (η*A) r hA hr
      hpreferred hfree' (le_rfl : r ≤ M.real (farLeftUnion n f b d (η*A)))
    have hmean := conditionB_endpointNegMean_from_good f μ hμ d (η*A+2*A+4*A/r) (r/4)
      (by positivity) (by positivity) hfixed
    have hcLower := @left_cost_outside_band n f.val (Nat.le_of_lt_succ f.isLt) (μ : Measure ℝᵒᵈ) hdual hμ' b d K hK.le hfree hcf
    change (K-1)*A*((c:ℝ)-f.val)/(W:ℝ) ≤ _ at hcLower
    have hcost : (K-1)*A*D ≤ costNat n (μ : Measure ℝᵒᵈ) b d f.val := by
      refine le_trans ?_ hcLower
      apply (le_div_iff₀ hW').mpr
      have hm := mul_le_mul_of_nonneg_left hfar' (by positivity : 0≤(K-1)*A)
      nlinarith only [hm]
    have hc := @cost_le_negativeMean n f (μ : Measure ℝᵒᵈ) hdual hμ' b d
    have hh := hcost.trans (hc.trans hmean)
    change (K-1)*A*D ≤ Real.exp (1/2)*(4*(23+|b|+|d|)*((η*A+2*A+4*A/r)/(r/4)+A/(r/4)^2)) at hh
    have hmul := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
    have he' : Real.exp (1/2)*(4*(23+|b|+|d|)*((η*A+2*A+4*A/r)/(r/4)+A/(r/4)^2))*r^2 =
      A*(C*(4*η+8)*r+32*C) := by unfold C;field_simp <;> ring
    rw [he'] at hmul
    have hquad : ((K-1)*D)*r^2 ≤ C*(4*η+8)*r+32*C := by
      apply le_of_mul_le_mul_left ?_ hA
      nlinarith only [hmul]
    change r ≤ 2*(C*(4*η+8))/((K-1)*D)+Real.sqrt (64*C/((K-1)*D))
    have h := quadratic_probability_bound r ((K-1)*D) (C*(4*η+8)) (32*C) hr0
      (by positivity) (by positivity) (by positivity) hquad
    simpa only [show 2*(32*C)=64*C by ring] using h

#print axioms conditionB_farLeftUnion_probability
end KpzJumpAudit.FiniteLPP
