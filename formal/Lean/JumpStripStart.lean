import JumpDrift

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem timeScale_free_pos (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1) (b d : ℝ)
    (hfree : freeMean n μ b d ≤ 0) :
    (∫ x, max 0 (freeScore n x b d) ∂Measure.infinitePi (fun _ : Site n => μ)) ≤
      timeScale n μ b d := by
  obtain ⟨y,hy⟩ := timeScale_preferred n μ b d n le_rfl
  exact free_pos_of_nonpositive_mean y μ hμ b d _ hfree hy

theorem endpoint_pos_integrable {n : ℕ} (y : Fin (n+1)) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d : ℝ) : Integrable (fun x => max 0 (endpointScore y x b d))
      (Measure.infinitePi (fun _ : Site n => μ)) := by
  refine Integrable.of_mem_Icc 0 ((n:ℝ)*(1+|b|+|d|))
    (measurable_const.max (endpoint_score_measurable y b d)).aemeasurable ?_
  filter_upwards [bounded_weights_ae n μ hμ] with x hx
  refine ⟨le_max_left _ _,max_le ?_ ((le_abs_self _).trans (endpoint_abs_bound y x b d hx))⟩
  positivity

/-- For each endpoint within the mean-deficit band, the negative first
moment is at most (K+1) A. -/
theorem band_endpoint_neg_mean (n : ℕ) (y : Fin (n+1)) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hfree : freeMean n μ b d ≤ 0) (hy : y.val ∈ timeBand n μ b d K) :
    endpointNegMean n y μ b d ≤ (K+1)*timeScale n μ b d := by
  have hb := (mem_timeBand_iff n μ b d K y.val).mp hy
  have hc := hb.2
  rw [costNat_eq n y.val (Nat.le_of_lt_succ y.isLt)] at hc
  change -endpointMean n y μ b d ≤ _ at hc
  have he : (fun x => endpointScore y x b d) =
      fun x => max 0 (endpointScore y x b d)-max 0 (-endpointScore y x b d) := by
    funext x
    rcases le_total 0 (endpointScore y x b d) with h | h
    · rw [max_eq_right h,max_eq_left (by linarith : -endpointScore y x b d≤0),sub_zero]
    · rw [max_eq_left h,max_eq_right (by linarith : 0≤ -endpointScore y x b d)]
      ring
  unfold endpointMean at hc
  rw [he,integral_sub (endpoint_pos_integrable y μ hμ b d) (endpoint_neg_integrable y μ hμ b d)] at hc
  have hp := integral_mono (endpoint_pos_integrable y μ hμ b d) (free_pos_integrable n μ hμ b d)
    (fun x => max_le_max_left _ (freeScore_ge_endpoint y x b d))
  have hf := timeScale_free_pos n μ hμ b d hfree
  unfold endpointNegMean
  nlinarith only [hc,hp,hf]

/-- Event of a high free score on the upper T layers, allowing any
starting site in D_T. All candidates are on one larger iid square. -/
def bandHigh (n : ℕ) (μ : Measure ℝᵒᵈ) (b d K H : ℝ) : Set (Site (n+n) → ℝᵒᵈ) :=
  {x | ∃ y : Fin (n+1), y.val ∈ timeBand n μ b d K ∧
    H < freeScore n (fun v => x (translateSite (n+n) n y.val n (by omega) (by omega) v)) b d}

/-- First bound in Lemma 13.1: from a full width of starting sites,
P(high free score > z A) ≤ 8/z for z≥4(K+1). -/
theorem bandHigh_probability (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K z : ℝ) (hK : 3 ≤ K) (hz : 4*(K+1) ≤ z)
    (hfree : ∀ m, freeMean m μ b d ≤ 0) :
    (Measure.infinitePi (fun _ : Site (n+n) => μ)).real
      (bandHigh n μ b d K (z*timeScale n μ b d)) ≤ 8/z := by
  classical
  let N := n+n
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let A := timeScale n μ b d
  let H := z*A
  let R := 2*((K+1)*A)
  let fp (x : Site N → ℝᵒᵈ) (v : Site n) :=
    x (translateSite N 0 0 n (by omega) (by omega) v)
  let fq (y : Fin (n+1)) (x : Site N → ℝᵒᵈ) (v : Site n) :=
    x (translateSite N n y.val n (by omega) (by omega) v)
  let E (y : Fin (n+1)) : Set (Site N → ℝᵒᵈ) :=
    {x | y.val ∈ timeBand n μ b d K ∧ H < freeScore n (fq y x) b d}
  let B (y : Fin (n+1)) : Set (Site N → ℝᵒᵈ) :=
    if y.val ∈ timeBand n μ b d K then {x | -R ≤ endpointScore y (fp x) b d} else univ
  let time (v : Site N) : ℕ := if n < layer v then 0 else 1
  let cut (_ : Fin (n+1)) := (0:ℕ)
  have hp : MeasurePreserving fp M (Measure.infinitePi (fun _ : Site n => μ)) :=
    translated_law μ N 0 0 n (by omega) (by omega)
  have hq y : MeasurePreserving (fq y) M (Measure.infinitePi (fun _ : Site n => μ)) :=
    translated_law μ N n y.val n (by omega) (by omega)
  have hmE y : MeasurableSet (E y) := by
    by_cases hy : y.val ∈ timeBand n μ b d K
    · have he : E y = {x | H < freeScore n (fq y x) b d} := by ext x; simp [E,hy]
      rw [he]
      exact measurableSet_lt measurable_const ((freeScore_measurable n b d).comp (hq y).measurable)
    · have he : E y = ∅ := by ext x; simp [E,hy]
      rw [he]; exact MeasurableSet.empty
  have hmB y : MeasurableSet (B y) := by
    by_cases hy : y.val ∈ timeBand n μ b d K
    · simpa [B,hy] using (measurableSet_le (f := fun _ : Site N → ℝᵒᵈ => -R)
        measurable_const ((endpoint_score_measurable y b d).comp hp.measurable))
    · simp [B,hy]
  have hreadE (y : Fin (n+1)) (x x' : Site N → ℝᵒᵈ)
      (h : EqOn x x' {v | time v ≤ cut y}) : x ∈ E y ↔ x' ∈ E y := by
    have hEq : freeScore n (fq y x) b d = freeScore n (fq y x') b d := by
      apply freeScore_no_initial_read
      intro v hv
      change 0 < v.1.val at hv
      have hv' : time (translateSite N n y.val n (by omega) (by omega) v) ≤ cut y := by
        have he : n < layer (translateSite N n y.val n (by omega) (by omega) v) := by change n<n+v.1.val;omega
        simp [time,cut,he]
      exact h hv'
    change (_ ∧ H < freeScore n (fq y x) b d) ↔ (_ ∧ H < freeScore n (fq y x') b d)
    rw [hEq]
  have hreadB (y : Fin (n+1)) (x x' : Site N → ℝᵒᵈ)
      (h : EqOn x x' {v | cut y < time v}) : x ∈ B y ↔ x' ∈ B y := by
    by_cases hy : y.val ∈ timeBand n μ b d K
    · have he : fp x = fp x' := by
        funext v
        have hv : cut y < time (translateSite N 0 0 n (by omega) (by omega) v) := by
          have hh : ¬n < layer (translateSite N 0 0 n (by omega) (by omega) v) := by change ¬n<0+v.1.val;omega
          simp [time,cut,hh]
        exact h hv
      simp [B,hy,he]
    · simp [B,hy]
  have hA : 1≤A := timeScale_ge_one n μ b d
  have hR : 0 < (K+1)*A := by positivity
  have hB (y : Fin (n+1)) : (1/2:ℝ)≤ M.real (B y) := by
    by_cases hy : y.val ∈ timeBand n μ b d K
    · have hmean := band_endpoint_neg_mean n y μ hμ b d K (hfree n) hy
      have hh := preferred_half_of_mean y μ hμ b d ((K+1)*A) hR hmean
      let U : Set (Site n → ℝᵒᵈ) := {x | -R ≤ endpointScore y x b d}
      have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable y b d)
      change (1/2:ℝ) ≤ (Measure.infinitePi (fun _ : Site n => μ)).real U at hh
      rw [← hp.measureReal_preimage hmU.nullMeasurableSet] at hh
      simpa [B,hy,U,Set.preimage] using hh
    · rw [show B y=univ by simp [B,hy],probReal_univ]
      norm_num
  have hsplice (y : Fin (n+1)) : firstEvent E y ∩ B y ⊆ freeHigh b d (H-R) := by
    rintro x ⟨hx,hb⟩
    have hEx : x ∈ E y := hx.1
    have hy := hEx.1
    have hpre : -R ≤ endpointScore y (fp x) b d := by simpa [B,hy] using hb
    have hsuf := hEx.2
    have hcat := concat_free_ge n n y x b d
    change endpointScore y (fp x) b d+freeScore n (fq y x) b d ≤ freeScore N x b d at hcat
    exact (freeHigh_iff x b d _).mpr (by linarith only [hpre,hsuf,hcat])
  have hprob := first_choice_bound (fun _ : Site N => μ) (OrderDual.toDual (0:ℝ))
    time cut monotone_const E B (freeHigh b d (H-R)) (1/2) hmE hmB hreadE hreadB hB hsplice
  have he : bandHigh n μ b d K H = ⋃ y, E y := by
    ext x
    rw [mem_iUnion]
    rfl
  rw [← he] at hprob
  have hA2 := timeScale_subadditive μ hμ b d n n
  have hmean := timeScale_free_pos N μ hμ b d (hfree N)
  have hmean' : (∫ x, max 0 (freeScore N x b d) ∂M) ≤ 2*A := by
    change _ ≤ timeScale N μ b d at hmean
    linarith only [hmean,hA2]
  have hzpos : 0<z := by linarith
  have hHR : z*A/2 ≤ H-R := by unfold H R; nlinarith only [mul_le_mul_of_nonneg_right hz (show 0≤A by linarith)]
  have hHRpos : 0<H-R := (by positivity : 0<z*A/2).trans_le hHR
  have hfreeHigh := free_high_of_mean N μ hμ b d (H-R) (2*A) hHRpos hmean'
  have hbound : 2*A/(H-R) ≤ 4/z := by
    apply (div_le_iff₀ hHRpos).mpr
    have hh := mul_le_mul_of_nonneg_left hHR (by positivity : 0≤4/z)
    have heq : (4/z)*(z*A/2)=2*A := by field_simp <;> norm_num
    rwa [heq] at hh
  change M.real (bandHigh n μ b d K H) ≤ 8/z
  change (1/2:ℝ)*M.real (bandHigh n μ b d K H) ≤ M.real (freeHigh b d (H-R)) at hprob
  change M.real (freeHigh b d (H-R)) ≤ 2*A/(H-R) at hfreeHigh
  linarith only [hprob,hfreeHigh.trans hbound,show 2*(4/z)=8/z by ring]

#print axioms band_endpoint_neg_mean
#print axioms bandHigh_probability
end KpzJumpAudit.FiniteLPP
