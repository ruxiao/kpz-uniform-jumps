import JumpShapeWidth
import JumpShapeCompare

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The actual *mean* endpoint cost, not just the negative-part moment,
is at least the asymptotic supporting-plane deficit. -/
theorem costNat_ge_deficit (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d : ℝ) (n j : ℕ) (hn : 0<n) (hj : j≤n) :
    (n:ℝ)*shapeDeficit μ d (j/(n:ℝ))≤
      costNat n (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d j := by
  let y : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  let b := LPP.Landscape.intercept (simplex μ) d
  have hshape : meanPassage μ (latticeEndpoint_nonneg n y)≤g μ (latticeEndpoint_nonneg n y) := by
    simpa [expected,meanPassage] using expected_div_le_shape hμ (latticeEndpoint_nonneg n y) (n := 1) one_ne_zero
  have hG := lattice_shape_simplex μ hμ n hn y
  have he : (n:ℝ)*shapeDeficit μ d (j/(n:ℝ))=
    b*n+d*j-(n:ℝ)*simplex μ (j/(n:ℝ)) := by
    unfold shapeDeficit b
    have hnr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp <;> ring
  change _≤costNat n (μ : Measure ℝᵒᵈ) b d j
  have hcost : costNat n (μ : Measure ℝᵒᵈ) b d j= -endpointMean n y (μ : Measure ℝᵒᵈ) b d := costNat_eq n j hj (μ : Measure ℝᵒᵈ) b d
  rw [hcost,he,endpointMean_eq_shape_mean n y μ hμ b d]
  change g μ (latticeEndpoint_nonneg n y)=(n:ℝ)*simplex μ (j/(n:ℝ)) at hG
  change _≤ -(meanPassage μ (latticeEndpoint_nonneg n y)-b*n-d*j)
  rw [←hG]
  linarith only [hshape]

theorem bandWidth_upper_sublevel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d K : ℝ) (hK : 1≤K) (T : ℕ) (hT : 0<T) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale T (μ : Measure ℝᵒᵈ) b d
    let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
    W≤K*T*deficitWidth μ d (A/T)+1 := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let B := timeBand T (μ : Measure ℝᵒᵈ) b d K
  let W : ℝ := B.card
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hA : 1≤A := timeScale_ge_one T _ b d
  have htr : (0:ℝ)<T := by exact_mod_cast hT
  have hne : B.Nonempty := by
    have h := @timeWidth_pos T (μ : Measure ℝᵒᵈ) hd hμ' b d K hK
    exact Finset.card_pos.mp h
  let l := B.min' hne
  let r := B.max' hne
  have hl : l∈B := Finset.min'_mem B hne
  have hr : r∈B := Finset.max'_mem B hne
  have hlr : l≤r := Finset.min'_le B r hr
  have HC : B.card≤r-l+1 := by
    have hsub : B⊆Finset.Icc l r := by
      intro v hv
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le B v hv,Finset.le_max' B v hv⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  have Hmem (j : ℕ) (hj : j∈B) : j/(T:ℝ)∈deficitSet μ d (K*(A/T)) := by
    obtain ⟨hj1,hj2⟩ := (mem_timeBand_iff T (μ : Measure ℝᵒᵈ) b d K j).mp hj
    have hcost := costNat_ge_deficit μ hμ d T j hT hj1
    have hdiv := (le_div_iff₀ htr).mpr (show shapeDeficit μ d (j/(T:ℝ))*T≤K*A by
      linarith only [hcost,hj2])
    exact ⟨⟨by positivity,(div_le_iff₀ htr).mpr (by rw [one_mul];exact_mod_cast hj1)⟩,by
      rw [←mul_div_assoc];exact hdiv⟩
  have hdist := distance_le_deficitWidth μ d (K*(A/T)) (r/(T:ℝ)) (l/(T:ℝ)) (Hmem r hr) (Hmem l hl)
  rw [←sub_div,abs_div,abs_of_pos htr,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlr))] at hdist
  have hh := (div_le_iff₀ htr).mp hdist
  have hcontract := deficitWidth_contract μ hμ d (A/T) K (by positivity) hK
  have hcc := mul_le_mul_of_nonneg_right hcontract htr.le
  have hWr : W≤(r:ℝ)-l+1 := by
    unfold W
    have h := (show (B.card:ℝ)≤((r-l+1:ℕ):ℝ) by exact_mod_cast HC)
    rwa [Nat.cast_add,Nat.cast_sub hlr,Nat.cast_one] at h
  change W≤_
  nlinarith only [hWr,hh,hcc]

/-- Exact second comparison of Eq.13.2, uniformly in time at a fixed slope. -/
theorem conditionB_shape_width_comparison (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∃ r : ℕ,10≤r ∧ ∃ L U : ℝ,0<L ∧ 0<U ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,0<T →
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
        L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T) := by
  obtain ⟨r,hr,θ,δ,C,hθ,hδ,hC,hfirst⟩ := conditionB_shape_comparison_first μ hμ d
  obtain ⟨B,hB,hinv⟩ := deficitWidth_inverse_time μ hμ d
  let K := (r:ℝ)^4
  let L := δ/(2*(Real.log C+θ))
  let U := K+2*B
  have hlog := Real.log_nonneg hC
  have hL : 0<L := by unfold L;positivity
  have hU : 0<U := by unfold U K;positivity
  refine ⟨r,hr,L,U,hL,hU,?_⟩
  dsimp only
  intro T hT
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
  let c := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)
  have hA : 1≤A := timeScale_ge_one T _ b d
  have hAr : 0<A := by linarith
  have hT1 : (1:ℝ)≤T := by exact_mod_cast (show 1≤T by omega)
  have hTr : (0:ℝ)<T := by linarith
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hW : 0≤W := by unfold W;positivity
  have H (x : ℝ) (hx : x∈deficitSet μ d (A/T)) :
      |T*x-c|≤W/δ*(Real.log C+θ) := by
    have h := hfirst T hT x hx.1
    change |T*x-c|≤W/δ*(Real.log C+θ*T*shapeDeficit μ d x/A) at h
    have h1 : (T:ℝ)*shapeDeficit μ d x≤A := by
      have H := (le_div_iff₀ hTr).mp hx.2
      nlinarith only [H]
    have h2 := (div_le_iff₀ hAr).mpr (show θ*T*shapeDeficit μ d x≤θ*A by
      nlinarith only [mul_le_mul_of_nonneg_left h1 hθ.le])
    exact h.trans (mul_le_mul_of_nonneg_left (show Real.log C+θ*T*shapeDeficit μ d x/A≤Real.log C+θ by linarith only [h2]) (by positivity))
  have hupper : deficitWidth μ d (A/T)≤(2*(W/δ*(Real.log C+θ)))/(T:ℝ) := by
    apply deficitWidth_le μ hμ d (A/T) _ (by positivity)
    intro x hx y hy
    have hx' := H x hx
    have hy' := H y hy
    have hh := abs_add_le (T*x-c) (-(T*y-c))
    rw [abs_neg,show T*x-c+ -(T*y-c)=(T:ℝ)*(x-y) by ring,abs_mul,abs_of_pos hTr] at hh
    exact (le_div_iff₀ hTr).mpr (by nlinarith only [hh,hx',hy'])
  have hmul := mul_le_mul_of_nonneg_left hupper (show 0≤L*(T:ℝ) by positivity)
  have he : L*(T:ℝ)*(2*(W/δ*(Real.log C+θ))/(T:ℝ))=W := by
    have h1 : Real.log C+θ≠0 := by linarith
    unfold L
    field_simp
  rw [he] at hmul
  have hWb := bandWidth_upper_sublevel μ hμ d K hK T hT
  change W≤K*T*deficitWidth μ d (A/T)+1 at hWb
  have hB' : 0<2*B := by positivity
  have hI := hinv T A hT1 hA
  have hI' := (div_le_iff₀ hB').mp hI
  change L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T)
  refine ⟨hmul,?_⟩
  unfold U
  nlinarith only [hI',hWb]

#print axioms conditionB_shape_width_comparison
end KpzJumpAudit.FiniteLPP
