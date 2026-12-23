import JumpTailMean

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem midpoint_convex_slopes (F : ℕ → ℝ) (N : ℕ)
    (hconv : ∀ j, 0 < j → j < N → 2*F j ≤ F (j-1)+F (j+1))
    (i j : ℕ) (hij : i ≤ j) (hj : j < N) :
    F (i+1)-F i ≤ F (j+1)-F j := by
  induction j generalizing i with
  | zero =>
    have he : i=0 := by omega
    simp [he]
  | succ j ih =>
    rcases lt_or_eq_of_le hij with hlt | he
    · have h := ih i (by omega) (by omega)
      have hnext := hconv (j+1) (by omega) hj
      rw [Nat.add_sub_cancel] at hnext
      linarith
    · simp [he]

theorem slope_sum_telescopes (F : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (F (i+1)-F i)) = F b-F a := by
  rw [Finset.sum_sub_distrib,shift_interval_sum F a b hab]
  ring

/-- Secants of a convex discrete sequence extrapolate monotonically. -/
theorem discrete_secant (F : ℕ → ℝ) (N : ℕ)
    (hconv : ∀ j, 0 < j → j < N → 2*F j ≤ F (j-1)+F (j+1))
    (c r y : ℕ) (hcr : c < r) (hry : r ≤ y) (hy : y ≤ N) :
    (F r-F c)*(y-r:ℕ) ≤ (F y-F r)*(r-c:ℕ) := by
  have h (j : ℕ) (hj : j ∈ Finset.Ico r y) :
      (F r-F c) ≤ (r-c:ℕ)*(F (j+1)-F j) := by
    rw [← slope_sum_telescopes F c r hcr.le]
    have hh := Finset.sum_le_sum (s := Finset.Ico c r)
      (f := fun i => F (i+1)-F i) (g := fun _ => F (j+1)-F j)
      (fun i hi => midpoint_convex_slopes F N hconv i j
        (by have := Finset.mem_Ico.mp hi; have := Finset.mem_Ico.mp hj;omega)
        (by have := Finset.mem_Ico.mp hj;omega))
    rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at hh
    exact hh
  have hh := Finset.sum_le_sum (s := Finset.Ico r y)
    (f := fun _ => F r-F c) (g := fun j => (r-c:ℕ)*(F (j+1)-F j)) h
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,← Finset.mul_sum,
    slope_sum_telescopes F r y hry] at hh
  nlinarith only [hh]

theorem costNat_nonneg (n : ℕ) (y : Fin (n+1)) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d : ℝ) (hfree : freeMean n μ b d ≤ 0) :
    0 ≤ costNat n μ b d y.val := by
  rw [costNat_eq n y.val (Nat.le_of_lt_succ y.isLt)]
  have h := integral_mono (endpoint_integrable y μ hμ b d) (freeScore_integrable n μ hμ b d)
    (fun x => freeScore_ge_endpoint y x b d)
  change endpointMean n y μ b d ≤ freeMean n μ b d at h
  linarith only [h,hfree]

theorem preferred_in_band (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 1 ≤ K) : preferredPos n μ b d ∈ timeBand n μ b d K := by
  rw [mem_timeBand_iff]
  refine ⟨preferredPos_le n μ b d,?_⟩
  have hc := cost_le_negativeMean n (preferredY n μ b d) μ hμ b d
  have he := preferredY_spec n μ b d
  have hb := preferred_le_timeScale_sub n n le_rfl μ b d
  have ha := timeScale_ge_one n μ b d
  have hmul := mul_le_mul_of_nonneg_right hK (show 0≤timeScale n μ b d by linarith)
  change costNat n μ b d (preferredY n μ b d).val ≤ _
  linarith only [hc,he,hb,hmul]

theorem timeWidth_pos (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 1 ≤ K) : 0 < timeWidth n μ b d K :=
  Finset.card_pos.mpr ⟨_,preferred_in_band n μ hμ b d K hK⟩

/-- Outside the mean-deficit band, convexity forces linear growth at
the scale A/W. This is the lower estimate in Lemma 13.1. -/
theorem right_cost_outside_band (n y : ℕ) (hyn : y≤ n) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 1 ≤ K) (hfree : freeMean n μ b d ≤ 0)
    (hy : preferredPos n μ b d + timeWidth n μ b d K ≤ y) :
    (K-1)*timeScale n μ b d * ((y:ℝ)-preferredPos n μ b d) /
      (timeWidth n μ b d K:ℝ) ≤ costNat n μ b d y := by
  classical
  let c := preferredPos n μ b d
  let A := timeScale n μ b d
  let W := timeWidth n μ b d K
  let F := costNat n μ b d
  have hc : c ∈ timeBand n μ b d K := preferred_in_band n μ hμ b d K hK
  have hW : 0 < W := timeWidth_pos n μ hμ b d K hK
  have hcy : c < y := by change c+W ≤ y at hy;omega
  have hyout : y ∉ timeBand n μ b d K := by
    intro h
    have hcW := band_distance_le_width n μ hμ b d K hcy.le hc h
    change y-c+1 ≤ W at hcW
    change c+W ≤ y at hy
    omega
  let S := (Finset.Icc c y).filter fun j => j ∉ timeBand n μ b d K
  have hS : S.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcy.le,le_rfl⟩,hyout⟩⟩
  let r := S.min' hS
  have hr := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hcr : c < r := by
    have hcr' := (Finset.mem_Icc.mp hr.1).1
    refine lt_of_le_of_ne hcr' ?_
    intro he
    have hh : r ∈ timeBand n μ b d K := by rw [← he];exact hc
    exact hr.2 hh
  have hry : r ≤ y := (Finset.mem_Icc.mp hr.1).2
  have hrn := hry.trans hyn
  have hcostR : K*A < F r := by
    by_contra! h
    exact hr.2 ((mem_timeBand_iff n μ b d K r).mpr ⟨hrn,h⟩)
  have hprev : r-1 ∈ timeBand n μ b d K := by
    by_contra hn
    have hm : r-1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hn⟩
    have hrle := Finset.min'_le S (r-1) hm
    change r≤ r-1 at hrle
    omega
  have hdist := band_distance_le_width n μ hμ b d K (show c≤ r-1 by omega) hc hprev
  have hrc : (r-c:ℕ) ≤ W := by change r-1-c+1 ≤ W at hdist;omega
  have hcostC : F c ≤ A := by
    have h := cost_le_negativeMean n (preferredY n μ b d) μ hμ b d
    have he := preferredY_spec n μ b d
    have hb := preferred_le_timeScale_sub n n le_rfl μ b d
    change F c ≤ A
    change F c ≤ _ at h
    linarith only [h,he,hb]
  have hnonC : 0≤ F c := costNat_nonneg n (preferredY n μ b d) μ hμ b d hfree
  have hnonY : 0≤ F y := costNat_nonneg n (⟨y,Nat.lt_succ_of_le hyn⟩ : Fin (n+1)) μ hμ b d hfree
  have hsec := discrete_secant F n (fun j hj hjn => costNat_midpoint n j hj hjn μ hμ b d) c r y hcr hry hyn
  have hrc' : (0:ℝ) < (r:ℝ)-c := sub_pos.mpr (by exact_mod_cast hcr)
  have hcy' : 0≤(y:ℝ)-c := sub_nonneg.mpr (by exact_mod_cast hcy.le)
  rw [Nat.cast_sub hry,Nat.cast_sub hcr.le] at hsec
  have hsec' : (F r-F c)*((y:ℝ)-c) ≤ (F y-F c)*((r:ℝ)-c) := by nlinarith only [hsec]
  have hcost : (K-1)*A ≤ F r-F c := by nlinarith only [hcostR,hcostC]
  have hbound := (mul_le_mul_of_nonneg_right hcost hcy').trans hsec'
  have hbound' : (K-1)*A*((y:ℝ)-c) ≤ F y*(r-c:ℕ) := by
    rw [Nat.cast_sub hcr.le]
    nlinarith only [hbound,mul_nonneg hnonC hrc'.le]
  have hW' : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  apply (div_le_iff₀ hW').mpr
  exact hbound'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hrc) hnonY)

#print axioms discrete_secant
#print axioms right_cost_outside_band
/-- The symmetric lower cost bound for displacements left of D_T. -/
theorem left_cost_outside_band (n y : ℕ) (hyn : y ≤ n) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 1 ≤ K) (hfree : freeMean n μ b d ≤ 0)
    (hy : y + timeWidth n μ b d K ≤ preferredPos n μ b d) :
    (K-1)*timeScale n μ b d * ((preferredPos n μ b d:ℝ)-y) /
      (timeWidth n μ b d K:ℝ) ≤ costNat n μ b d y := by
  classical
  let c := preferredPos n μ b d
  let A := timeScale n μ b d
  let W := timeWidth n μ b d K
  let F := costNat n μ b d
  have hc : c ∈ timeBand n μ b d K := preferred_in_band n μ hμ b d K hK
  have hcn : c ≤ n := preferredPos_le n μ b d
  have hW : 0 < W := timeWidth_pos n μ hμ b d K hK
  have hyc : y < c := by change y+W ≤ c at hy;omega
  have hyout : y ∉ timeBand n μ b d K := by
    intro h
    have hcW := band_distance_le_width n μ hμ b d K hyc.le h hc
    change c-y+1 ≤ W at hcW
    change y+W ≤ c at hy
    omega
  let S := (Finset.Icc y c).filter fun j => j ∉ timeBand n μ b d K
  have hS : S.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hyc.le⟩,hyout⟩⟩
  let r := S.max' hS
  have hr := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hrc : r < c := by
    have hrc' := (Finset.mem_Icc.mp hr.1).2
    refine lt_of_le_of_ne hrc' ?_
    intro he
    have hh : r ∈ timeBand n μ b d K := by rw [he];exact hc
    exact hr.2 hh
  have hyr : y ≤ r := (Finset.mem_Icc.mp hr.1).1
  have hrn := hrc.le.trans hcn
  have hcostR : K*A < F r := by
    by_contra! h
    exact hr.2 ((mem_timeBand_iff n μ b d K r).mpr ⟨hrn,h⟩)
  have hnext : r+1 ∈ timeBand n μ b d K := by
    by_contra hn
    have hm : r+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hn⟩
    have hrle := Finset.le_max' S (r+1) hm
    change r+1 ≤ r at hrle
    omega
  have hdist := band_distance_le_width n μ hμ b d K (show r+1 ≤ c by omega) hnext hc
  have hrc' : (c-r:ℕ) ≤ W := by change c-(r+1)+1 ≤ W at hdist;omega
  have hcostC : F c ≤ A := by
    have h := cost_le_negativeMean n (preferredY n μ b d) μ hμ b d
    have he := preferredY_spec n μ b d
    have hb := preferred_le_timeScale_sub n n le_rfl μ b d
    change F c ≤ A
    change F c ≤ _ at h
    linarith only [h,he,hb]
  have hnonC : 0 ≤ F c := costNat_nonneg n (preferredY n μ b d) μ hμ b d hfree
  have hnonY : 0 ≤ F y := costNat_nonneg n (⟨y,Nat.lt_succ_of_le hyn⟩ : Fin (n+1)) μ hμ b d hfree
  have hsec : (F r-F y)*(c-r:ℕ) ≤ (F c-F r)*(r-y:ℕ) := by
    rcases lt_or_eq_of_le hyr with hlt | hEq
    · exact discrete_secant F n (fun j hj hjn => costNat_midpoint n j hj hjn μ hμ b d) y r c hlt hrc.le hcn
    · simp [hEq]
  have hrc'' : (0:ℝ) < (c:ℝ)-r := sub_pos.mpr (by exact_mod_cast hrc)
  have hyc' : 0 ≤ (c:ℝ)-y := sub_nonneg.mpr (by exact_mod_cast hyc.le)
  rw [Nat.cast_sub hrc.le,Nat.cast_sub hyr] at hsec
  have hsec' : (F r-F c)*((c:ℝ)-y) ≤ (F y-F c)*((c:ℝ)-r) := by nlinarith only [hsec]
  have hcost : (K-1)*A ≤ F r-F c := by nlinarith only [hcostR,hcostC]
  have hbound := (mul_le_mul_of_nonneg_right hcost hyc').trans hsec'
  have hbound' : (K-1)*A*((c:ℝ)-y) ≤ F y*(c-r:ℕ) := by
    rw [Nat.cast_sub hrc.le]
    nlinarith only [hbound,mul_nonneg hnonC hrc''.le]
  have hW' : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  apply (div_le_iff₀ hW').mpr
  exact hbound'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hrc') hnonY)

#print axioms left_cost_outside_band
end KpzJumpAudit.FiniteLPP
