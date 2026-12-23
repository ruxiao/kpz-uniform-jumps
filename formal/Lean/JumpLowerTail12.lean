import JumpReverse

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem score_abs_bound {n : ℕ} {y : Fin (n+1)} (p : Path n y)
    (x : Site n → ℝᵒᵈ) (b d : ℝ)
    (hx : ∀ v, 0 ≤ OrderDual.ofDual (x v) ∧ OrderDual.ofDual (x v) ≤ 1) :
    |prefixScore x b d p n| ≤ (n:ℝ)*(1+|b|+|d|) := by
  unfold prefixScore
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ j ∈ Finset.range n, |stepScore x b d p j|) ≤
        ∑ j ∈ Finset.range n, (1+|b|+|d|) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      obtain ⟨hl,hu⟩ := vertex_step p i hi'
      have hδ : 0 ≤ ((vertex p (i+1)).2.val - (vertex p i).2.val : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast hl)
      have hδ' : ((vertex p (i+1)).2.val - (vertex p i).2.val : ℝ) ≤ 1 := by
        have hh : ((vertex p (i+1)).2.val : ℝ) ≤ (vertex p i).2.val+1 := by exact_mod_cast hu
        linarith
      have hmul : |d * ((vertex p (i+1)).2.val - (vertex p i).2.val : ℝ)| ≤ |d| := by
        rw [abs_mul,abs_of_nonneg hδ]
        exact (mul_le_mul_of_nonneg_left hδ' (abs_nonneg _)).trans_eq (mul_one _)
      unfold stepScore
      have h₁ := abs_sub (OrderDual.ofDual (x (vertex p (i+1)))) b
      have h₂ := abs_sub (OrderDual.ofDual (x (vertex p (i+1)))-b)
        (d*((vertex p (i+1)).2.val-(vertex p i).2.val : ℝ))
      rw [abs_of_nonneg (hx (vertex p (i+1))).1] at h₁
      linarith only [hmul,h₁,h₂,(hx (vertex p (i+1))).2]
    _ = _ := by simp; ring

theorem endpoint_abs_bound {n : ℕ} (y : Fin (n+1)) (x : Site n → ℝᵒᵈ) (b d : ℝ)
    (hx : ∀ v, 0 ≤ OrderDual.ofDual (x v) ∧ OrderDual.ofDual (x v) ≤ 1) :
    |endpointScore y x b d| ≤ (n:ℝ)*(1+|b|+|d|) := by
  obtain ⟨p,hp⟩ := endpointScore_attained y x b d
  rw [hp]
  exact score_abs_bound p x b d hx

def freeScore (n : ℕ) (x : Site n → ℝᵒᵈ) (b d : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (n+1))).sup' ⟨0,Finset.mem_univ _⟩
    (fun y => endpointScore y x b d)

theorem freeScore_attained (n : ℕ) (x : Site n → ℝᵒᵈ) (b d : ℝ) :
    ∃ y : Fin (n+1), freeScore n x b d = endpointScore y x b d := by
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_eq_sup'
    (⟨0,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (n+1))).Nonempty)
    (fun y => endpointScore y x b d)
  exact ⟨y,hy⟩

theorem freeScore_ge_endpoint {n : ℕ} (y : Fin (n+1)) (x : Site n → ℝᵒᵈ) (b d : ℝ) :
    endpointScore y x b d ≤ freeScore n x b d :=
  Finset.le_sup' (s := Finset.univ) (fun y : Fin (n+1) => endpointScore y x b d) (Finset.mem_univ y)

theorem freeHigh_iff {n : ℕ} (x : Site n → ℝᵒᵈ) (b d H : ℝ) :
    x ∈ freeHigh b d H ↔ H < freeScore n x b d := by
  constructor
  · rintro ⟨y,p,hp⟩
    have hp' : prefixScore x b d p n ≤ endpointScore y x b d :=
      Finset.le_sup' (s := Finset.univ) (fun p : Path n y => prefixScore x b d p n) (Finset.mem_univ p)
    exact hp.trans_le (hp'.trans (freeScore_ge_endpoint y x b d))
  · intro hx
    obtain ⟨y,hy⟩ := freeScore_attained n x b d
    obtain ⟨p,hp⟩ := endpointScore_attained y x b d
    exact ⟨y,p,by simpa [hy,hp] using hx⟩

theorem freeScore_measurable (n : ℕ) (b d : ℝ) :
    Measurable (fun x : Site n → ℝᵒᵈ => freeScore n x b d) := by
  unfold freeScore
  convert Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (n+1))))
    ⟨0,Finset.mem_univ _⟩ (fun y _ => endpoint_score_measurable y b d) using 1
  funext x
  exact (Finset.sup'_apply (⟨0,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (n+1))).Nonempty)
    (fun y x => endpointScore y x b d) x).symm

theorem bounded_weights_ae (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : Site n => μ),
      ∀ v, 0 ≤ OrderDual.ofDual (x v) ∧ OrderDual.ofDual (x v) ≤ 1 :=
  ae_all_iff.mpr fun v => (measurePreserving_eval_infinitePi (fun _ : Site n => μ) v).quasiMeasurePreserving.ae hμ

theorem endpoint_neg_integrable {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1) (b d : ℝ) :
    Integrable (fun x => max 0 (-endpointScore y x b d)) (Measure.infinitePi (fun _ : Site n => μ)) := by
  refine Integrable.of_mem_Icc 0 ((n:ℝ)*(1+|b|+|d|))
    (measurable_const.max (endpoint_score_measurable y b d).neg).aemeasurable ?_
  filter_upwards [bounded_weights_ae n μ hμ] with x hx
  have h := endpoint_abs_bound y x b d hx
  refine ⟨le_max_left _ _,max_le ?_ ((neg_le_abs _).trans h)⟩
  positivity

theorem free_pos_integrable (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1) (b d : ℝ) :
    Integrable (fun x => max 0 (freeScore n x b d)) (Measure.infinitePi (fun _ : Site n => μ)) := by
  refine Integrable.of_mem_Icc 0 ((n:ℝ)*(1+|b|+|d|))
    (measurable_const.max (freeScore_measurable n b d)).aemeasurable ?_
  filter_upwards [bounded_weights_ae n μ hμ] with x hx
  obtain ⟨y,hy⟩ := freeScore_attained n x b d
  rw [hy]
  refine ⟨le_max_left _ _,max_le ?_ ((le_abs_self _).trans (endpoint_abs_bound y x b d hx))⟩
  positivity

theorem preferred_half_of_mean {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d A : ℝ) (hA : 0 < A)
    (hmean : ∫ x, max 0 (-endpointScore y x b d) ∂Measure.infinitePi (fun _ : Site n => μ) ≤ A) :
    (1/2:ℝ) ≤ (Measure.infinitePi (fun _ : Site n => μ)).real {x | -(2*A) ≤ endpointScore y x b d} := by
  let M := Measure.infinitePi (fun _ : Site n => μ)
  let E : Set (Site n → ℝᵒᵈ) := {x | -(2*A) ≤ endpointScore y x b d}
  have hm : MeasurableSet E := measurableSet_le measurable_const (endpoint_score_measurable y b d)
  have hsub : Eᶜ ⊆ {x | 2*A ≤ max 0 (-endpointScore y x b d)} := by
    intro x hx
    have hh : ¬ -(2*A) ≤ endpointScore y x b d := hx
    have hlt : endpointScore y x b d < -(2*A) := lt_of_not_ge hh
    have hle : 2*A ≤ -endpointScore y x b d := by linarith only [hlt]
    exact hle.trans (le_max_right _ _)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := M) (f := fun x => max 0 (-endpointScore y x b d))
    (Filter.Eventually.of_forall fun _ => le_max_left _ _) (endpoint_neg_integrable y μ hμ b d) (2*A)
  have hbound := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := M) hsub) (by positivity : 0 ≤ 2*A)).trans (hmark.trans hmean)
  rw [measureReal_compl hm,probReal_univ] at hbound
  change (1/2:ℝ) ≤ M.real E
  by_contra! h
  have hh := mul_lt_mul_of_pos_left (show (1/2:ℝ)<1-M.real E by linarith) (by positivity : 0 < 2*A)
  linarith only [hh,hbound]

theorem free_high_of_mean (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d T A : ℝ) (hT : 0 < T)
    (hmean : ∫ x, max 0 (freeScore n x b d) ∂Measure.infinitePi (fun _ : Site n => μ) ≤ A) :
    (Measure.infinitePi (fun _ : Site n => μ)).real (freeHigh b d T) ≤ A/T := by
  let M := Measure.infinitePi (fun _ : Site n => μ)
  have hsub : freeHigh b d T ⊆ {x | T ≤ max 0 (freeScore n x b d)} := by
    intro x hx
    exact ((freeHigh_iff x b d T).mp hx).le.trans (le_max_right _ _)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := M)
    (f := fun x => max 0 (freeScore n x b d))
    (Filter.Eventually.of_forall fun _ => le_max_left _ _)
    (free_pos_integrable n μ hμ b d) T
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := M) hsub) hT.le).trans (hmark.trans hmean)
  exact (le_div_iff₀ hT).mpr (by simpa [mul_comm] using h)

/-- Complete finite probability part of Eq. (12.2). The only
probabilistic inputs left are the preferred endpoint negative first
moments, the free positive first moment, and the given good endpoint
probability. The adaptive stopping and all real BKR bands are proved. -/
theorem finite_LPP_lower_tail_12_2 {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d A u r : ℝ) (hA : 0 < A) (hu : 0 ≤ u) (hr : 0 < r)
    (hpreferred : ∀ h ≤ n, ∃ z : Fin (h+1),
      ∫ x, max 0 (-endpointScore z x b d) ∂Measure.infinitePi (fun _ : Site h => μ) ≤ A)
    (hfree : ∫ x, max 0 (freeScore n x b d) ∂Measure.infinitePi (fun _ : Site n => μ) ≤ A)
    (hgood : r ≤ (Measure.infinitePi (fun _ : Site n => μ)).real (highEndpoint y b d u))
    (k : ℕ) :
    let H := 1+2*A+8*A/r
    let s := u+2*H+|b|+|d|+1
    (Measure.infinitePi (fun _ : Site n => μ)).real
      {x | endpointScore y x b d ≤ -(2*(k:ℝ))*s} ≤ (1-r/2)^k := by
  dsimp only
  let H := 1+2*A+8*A/r
  let s := u+2*H+|b|+|d|+1
  have hH : 0 < H := by unfold H; positivity
  have hs : 0 < s := by unfold s; positivity
  have hs' : |b|+|d| ≤ s := by unfold s; linarith
  have hsmall : u+2*H < s := by unfold s; linarith [abs_nonneg b,abs_nonneg d]
  have hcont : ∀ j : Cut n,
      (1/2:ℝ) ≤ (Measure.infinitePi (fun _ : Site n => μ)).real (continuationAt b d (2*A) j) := by
    apply continuation_of_preferred μ b d (2*A)
    intro h hh
    obtain ⟨z,hz⟩ := hpreferred h hh
    exact ⟨z,preferred_half_of_mean z μ hμ b d A hA hz⟩
  have hbound (T : ℝ) (hT : 8*A/r ≤ T) :
      (Measure.infinitePi (fun _ : Site n => μ)).real (freeHigh b d T) ≤ r/8 := by
    have hp : 0<T := (by positivity : 0<8*A/r).trans_le hT
    refine (free_high_of_mean n μ hμ b d T A hp hfree).trans ?_
    apply (div_le_iff₀ hp).mpr
    have he : (r/8)*(8*A/r)=A := by field_simp
    exact he.symm.le.trans (mul_le_mul_of_nonneg_left hT (by positivity))
  have hpre' := first_high_prefix_LPP y (fun _ => μ) b d H (2*A) hcont
  have hpre1 := first_high_prefix_LPP y (fun _ => μ) b d (H-1) (2*A) hcont
  have hb := hbound (H-2*A) (by unfold H;linarith)
  have hb1 := hbound (H-1-2*A) (by unfold H;linarith)
  have hsuf := high_suffix_le_prefix y μ hμ b d H
  exact endpoint_exponential_BK y (fun _ => μ) b d s u H r hs hs' hsmall k
    (fun _ => hμ.mono fun _ h => h.1) hgood (by linarith) (by linarith)

#print axioms finite_LPP_lower_tail_12_2
theorem free_neg_integrable (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1) (b d : ℝ) :
    Integrable (fun x => max 0 (-freeScore n x b d)) (Measure.infinitePi (fun _ : Site n => μ)) := by
  refine Integrable.of_mem_Icc 0 ((n:ℝ)*(1+|b|+|d|))
    (measurable_const.max (freeScore_measurable n b d).neg).aemeasurable ?_
  filter_upwards [bounded_weights_ae n μ hμ] with x hx
  obtain ⟨y,hy⟩ := freeScore_attained n x b d
  rw [hy]
  refine ⟨le_max_left _ _,max_le ?_ ((neg_le_abs _).trans (endpoint_abs_bound y x b d hx))⟩
  positivity

/-- The positive-part free first moment is bounded by the preferred
endpoint negative moment once the free-score mean is nonpositive.
The only remaining input to this deduction is the sign of the free mean. -/
theorem free_pos_of_nonpositive_mean {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d A : ℝ)
    (hmean : ∫ x, freeScore n x b d ∂Measure.infinitePi (fun _ : Site n => μ) ≤ 0)
    (hneg : ∫ x, max 0 (-endpointScore y x b d) ∂Measure.infinitePi (fun _ : Site n => μ) ≤ A) :
    ∫ x, max 0 (freeScore n x b d) ∂Measure.infinitePi (fun _ : Site n => μ) ≤ A := by
  have he : (fun x => freeScore n x b d) =
      fun x => max 0 (freeScore n x b d)-max 0 (-freeScore n x b d) := by
    funext x
    rcases le_total 0 (freeScore n x b d) with h | h
    · rw [max_eq_right h,max_eq_left (by linarith : -freeScore n x b d ≤ 0),sub_zero]
    · rw [max_eq_left h,max_eq_right (by linarith : 0 ≤ -freeScore n x b d)]
      ring
  rw [he,integral_sub (free_pos_integrable n μ hμ b d) (free_neg_integrable n μ hμ b d)] at hmean
  have hcomp := integral_mono (free_neg_integrable n μ hμ b d)
      (endpoint_neg_integrable y μ hμ b d)
      (fun x => max_le_max_left _ (neg_le_neg (freeScore_ge_endpoint y x b d)))
  linarith only [hmean,hcomp,hneg]

/-- All real z, no integer-grid restriction on scores. -/
theorem finite_LPP_lower_tail_exp {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d A u r z : ℝ) (hA : 0 < A) (hu : 0 ≤ u) (hr : 0 < r) (hz : 0 ≤ z)
    (hpreferred : ∀ h ≤ n, ∃ e : Fin (h+1),
      ∫ x, max 0 (-endpointScore e x b d) ∂Measure.infinitePi (fun _ : Site h => μ) ≤ A)
    (hfreeMean : ∫ x, freeScore n x b d ∂Measure.infinitePi (fun _ : Site n => μ) ≤ 0)
    (hgood : r ≤ (Measure.infinitePi (fun _ : Site n => μ)).real (highEndpoint y b d u)) :
    let H := 1+2*A+8*A/r
    let s := u+2*H+|b|+|d|+1
    (Measure.infinitePi (fun _ : Site n => μ)).real {x | endpointScore y x b d ≤ -z} ≤
      Real.exp (1/2 - r*z/(4*s)) := by
  dsimp only
  let H := 1+2*A+8*A/r
  let s := u+2*H+|b|+|d|+1
  have hH : 0 < H := by unfold H;positivity
  have hs : 0 < s := by unfold s;positivity
  have hr1 : r ≤ 1 := hgood.trans measureReal_le_one
  let k := ⌊z/(2*s)⌋₊
  have hk : (k:ℝ) ≤ z/(2*s) := Nat.floor_le (by positivity)
  have hk' : z/(2*s) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkz : (2*(k:ℝ))*s ≤ z := by
    have hh := (le_div_iff₀ (by positivity : 0<2*s)).mp hk
    linarith only [hh,show (2*(k:ℝ))*s = (k:ℝ)*(2*s) by ring]
  obtain ⟨e,he⟩ := hpreferred n le_rfl
  have hfree := free_pos_of_nonpositive_mean e μ hμ b d A hfreeMean he
  have hbound := finite_LPP_lower_tail_12_2 y μ hμ b d A u r hA hu hr hpreferred hfree hgood k
  dsimp only at hbound
  have hsub : {x | endpointScore y x b d ≤ -z} ⊆
      {x | endpointScore y x b d ≤ -(2*(k:ℝ))*s} := by
    intro x hx
    change endpointScore y x b d ≤ -(2*(k:ℝ))*s
    have hh : endpointScore y x b d ≤ -z := hx
    linarith only [hh,hkz]
  refine (measureReal_mono hsub).trans (hbound.trans ?_)
  have hbase : 1-r/2 ≤ Real.exp (-r/2) := by linarith [Real.add_one_le_exp (-r/2)]
  have hbase0 : 0 ≤ 1-r/2 := by linarith
  refine (pow_le_pow_left₀ hbase0 hbase k).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hmult := mul_lt_mul_of_pos_left hk' (by positivity : 0<r/2)
  have hrel : (r/2)*(z/(2*s)) = r*z/(4*s) := by field_simp; ring
  rw [hrel] at hmult
  nlinarith only [hmult,hr1]

#print axioms free_pos_of_nonpositive_mean
#print axioms finite_LPP_lower_tail_exp
end KpzJumpAudit.FiniteLPP
