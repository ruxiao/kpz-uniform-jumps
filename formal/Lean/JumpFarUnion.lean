import JumpWideMonge
import LPP.Vendor.FPP.HarrisInequality

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem prefixScore_antitone {n : ℕ} {y : Fin (n+1)} (p : Path n y)
    (b d : ℝ) (i : ℕ) (hi : i ≤ n) :
    Antitone (fun x : Site n → ℝᵒᵈ => prefixScore x b d p i) := by
  intro x x' h
  change prefixScore x' b d p i ≤ prefixScore x b d p i
  rw [prefix_plane x b d p i hi,prefix_plane x' b d p i hi]
  have hs : (∑ j ∈ Finset.range i, OrderDual.ofDual (x (vertex p (j+1)))) ≥
      ∑ j ∈ Finset.range i, OrderDual.ofDual (x' (vertex p (j+1))) :=
    Finset.sum_le_sum fun j _ => (show OrderDual.ofDual (x' (vertex p (j+1))) ≤ OrderDual.ofDual (x (vertex p (j+1))) from h (vertex p (j+1)))
  linarith only [hs]

theorem endpointScore_antitone {n : ℕ} (y : Fin (n+1)) (b d : ℝ) :
    Antitone (fun x : Site n → ℝᵒᵈ => endpointScore y x b d) := by
  intro x x' h
  obtain ⟨p,hp⟩ := endpointScore_attained y x' b d
  change endpointScore y x' b d ≤ endpointScore y x b d
  rw [hp]
  exact (prefixScore_antitone p b d n le_rfl h).trans (Finset.le_sup' (s := Finset.univ)
    (fun p : Path n y => prefixScore x b d p n) (Finset.mem_univ p))

theorem wideEndpoint_antitone (n : ℕ) (k e : Fin (n+1)) (b d : ℝ) :
    Antitone (fun x => wideEndpoint n k e x b d) := by
  intro x x' h
  exact endpointScore_antitone _ b d (fun v => h (translateSite (n+n) 0 k.val n (by omega) (by omega) v))

theorem wideEndpoint_measurable (n : ℕ) (k e : Fin (n+1)) (b d : ℝ) :
    Measurable (fun x => wideEndpoint n k e x b d) :=
  (endpoint_score_measurable _ b d).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem harris_lower_realProduct {ι : Type*} (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    {E B : Set (ι → ℝᵒᵈ)} (hE : IsLowerSet E) (hB : IsLowerSet B)
    (hmE : MeasurableSet E) (hmB : MeasurableSet B) :
    (Measure.infinitePi (fun _ : ι => μ)).real E *
      (Measure.infinitePi (fun _ : ι => μ)).real B ≤ (Measure.infinitePi (fun _ : ι => μ)).real (E ∩ B) := by
  let hdouble : IsProbabilityMeasure (μ : Measure ℝᵒᵈᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  exact @AhlbergHoffman.Strict.Percolation.infinitePi_harris ι (fun _ => ℝᵒᵈᵒᵈ) _
    (fun _ => μ) (fun _ => hdouble) _ E B (fun _ _ h => hE h) (fun _ _ h => hB h) hmE hmB

def farUnion (n : ℕ) (f : Fin (n+1)) (b d u : ℝ) : Set (Site (n+n) → ℝᵒᵈ) :=
  {x | ∃ e : Fin (n+1), f.val ≤ e.val ∧ -u ≤ wideEndpoint n 0 e x b d}

/-- The swap-and-Harris comparison in Lemma 13.1. A far terminal may
be chosen after seeing the entire environment. A preferred competitor
from a to f has probability ≥1/2; a bound on its free maximum restores
a good score at the prescribed threshold terminal f. -/
theorem farUnion_to_fixed_endpoint (n : ℕ) (f a : Fin (n+1)) (haf : a.val ≤ f.val)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d A u r : ℝ) (hA : 0 < A) (hr : 0 < r)
    (hpreferred : endpointNegMean n ⟨f.val-a.val,by omega⟩ μ b d ≤ A)
    (hfree : (∫ x, max 0 (freeScore n x b d) ∂Measure.infinitePi (fun _ : Site n => μ)) ≤ A)
    (hfar : r ≤ (Measure.infinitePi (fun _ : Site (n+n) => μ)).real (farUnion n f b d u)) :
    r/4 ≤ (Measure.infinitePi (fun _ : Site n => μ)).real
      (highEndpoint f b d (u+2*A+4*A/r)) := by
  let M := Measure.infinitePi (fun _ : Site (n+n) => μ)
  let E := farUnion n f b d u
  let B : Set (Site (n+n) → ℝᵒᵈ) := {x | -(2*A) ≤ wideEndpoint n a f x b d}
  let G : Set (Site (n+n) → ℝᵒᵈ) := {x | 4*A/r < freeScore n (wideEnv n a x) b d}
  let V : Set (Site (n+n) → ℝᵒᵈ) := {x | -(u+2*A+4*A/r) ≤ wideEndpoint n 0 f x b d}
  have hmE : MeasurableSet E := by
    have he : E = ⋃ e : Fin (n+1), ⋃ (_ : f.val ≤ e.val), {x | -u ≤ wideEndpoint n 0 e x b d} := by
      ext x; simp [E,farUnion]
    rw [he]
    exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const (wideEndpoint_measurable n 0 e b d)
  have hmB : MeasurableSet B := measurableSet_le measurable_const (wideEndpoint_measurable n a f b d)
  have hlE : IsLowerSet E := by
    intro x x' hx hx'
    obtain ⟨e,he,hs⟩ := hx'
    exact ⟨e,he,hs.trans (wideEndpoint_antitone n 0 e b d hx)⟩
  have hlB : IsLowerSet B := by
    intro x x' hx hx'
    exact hx'.trans (wideEndpoint_antitone n a f b d hx)
  have hH := harris_lower_realProduct μ hlE hlB hmE hmB
  have hB : (1/2:ℝ) ≤ M.real B := by
    have h := preferred_half_of_mean (⟨f.val-a.val,by omega⟩ : Fin (n+1)) μ hμ b d A hA hpreferred
    let U : Set (Site n → ℝᵒᵈ) := {x | -(2*A) ≤ endpointScore ⟨f.val-a.val,by omega⟩ x b d}
    have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable _ b d)
    have he : B = (wideEnv n a) ⁻¹' U := rfl
    rw [he,(wideEnv_law n a μ).measureReal_preimage hmU.nullMeasurableSet]
    exact h
  have hG : M.real G ≤ r/4 := by
    have hpos : 0 < 4*A/r := by positivity
    have h := free_high_of_mean n μ hμ b d (4*A/r) A hpos hfree
    let U := freeHigh (n := n) b d (4*A/r)
    have hmU : MeasurableSet U := by
      have he : U = {x | 4*A/r < freeScore n x b d} := by ext x; exact freeHigh_iff x b d _
      rw [he]
      exact measurableSet_lt measurable_const (freeScore_measurable n b d)
    have he : G = (wideEnv n a) ⁻¹' U := by ext x; exact (freeHigh_iff (wideEnv n a x) b d _).symm
    rw [he,(wideEnv_law n a μ).measureReal_preimage hmU.nullMeasurableSet]
    exact h.trans_eq (by field_simp)
  have hsub : E ∩ B ⊆ G ∪ V := by
    rintro x ⟨hx,hb⟩
    by_cases hg : x ∈ G
    · exact Or.inl hg
    · obtain ⟨e,he,hscore⟩ := hx
      have hm := wide_monge n a e f haf he x b d
      have hfree' : wideEndpoint n a e x b d ≤ freeScore n (wideEnv n a x) b d :=
        freeScore_ge_endpoint _ _ b d
      have hg' : freeScore n (wideEnv n a x) b d ≤ 4*A/r := le_of_not_gt hg
      have hb' : -(2*A) ≤ wideEndpoint n a f x b d := hb
      have hv : -(u+2*A+4*A/r) ≤ wideEndpoint n 0 f x b d := by linarith only [hm,hfree',hg',hb',hscore]
      exact Or.inr hv
  have hM : r/2 ≤ M.real (E ∩ B) := by
    change M.real E*M.real B ≤ M.real (E ∩ B) at hH
    have h1 := mul_le_mul hfar hB (by norm_num : 0 ≤ (1/2:ℝ)) (measureReal_nonneg (μ := M) (s := E))
    linarith only [h1.trans hH]
  have hV : r/4 ≤ M.real V := by
    have h := (measureReal_mono (μ := M) hsub).trans (measureReal_union_le ..)
    linarith only [hM,hG,h]
  let U := highEndpoint f b d (u+2*A+4*A/r)
  have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable f b d)
  have he : V = (wideEnv n 0) ⁻¹' U := by
    ext x
    change -(u+2*A+4*A/r) ≤ wideEndpoint n 0 f x b d ↔
      -(u+2*A+4*A/r) ≤ endpointScore f (wideEnv n 0 x) b d
    have h : (⟨f.val-(0 : Fin (n+1)).val,lt_of_le_of_lt (Nat.sub_le ..) f.isLt⟩ : Fin (n+1))=f := Fin.ext (by simp)
    simp [wideEndpoint,h]
  rwa [he,(wideEnv_law n 0 μ).measureReal_preimage hmU.nullMeasurableSet] at hV

#print axioms farUnion_to_fixed_endpoint
open LPP.Shape

/-- Tail of the entire rightward far-endpoint event, not a union bound
over individual endpoints. This is the long-path estimate of §13.1
at a fixed start, proved on the original common environment. -/
theorem conditionB_farUnion_probability {n : ℕ} (f : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d η D K : ℝ) (hη : 0 ≤ η) (hD : 1 ≤ D) (hK : 1 < K)
    (hfar : let b := LPP.Landscape.intercept (simplex μ) d
      D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ) ≤
        (f.val:ℝ)-preferredPos n (μ : Measure ℝᵒᵈ) b d) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    let C := Real.exp (1/2)*4*(23+|b|+|d|)
    (Measure.infinitePi (fun _ : Site (n+n) => (μ : Measure ℝᵒᵈ))).real (farUnion n f b d (η*A)) ≤
      2*(C*(4*η+8))/((K-1)*D)+Real.sqrt (64*C/((K-1)*D)) := by
  let hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only at hfar ⊢
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale n (μ : Measure ℝᵒᵈ) b d
  let C := Real.exp (1/2)*4*(23+|b|+|d|)
  let W := timeWidth n (μ : Measure ℝᵒᵈ) b d K
  let c := preferredPos n (μ : Measure ℝᵒᵈ) b d
  let M : Measure (Site (n+n) → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site (n+n) => (μ : Measure ℝᵒᵈ))
  let r := M.real (farUnion n f b d (η*A))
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
  have hfar' : D*(W:ℝ) ≤ (f.val:ℝ)-c := hfar
  have hWD : (W:ℝ) ≤ D*(W:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right hD hW'.le]
  have hcf : c+W ≤ f.val := by
    exact_mod_cast (show (c:ℝ)+(W:ℝ) ≤ f.val by linarith)
  let a : Fin (n+1) := ⟨f.val-c,by omega⟩
  have haf : a.val ≤ f.val := Nat.sub_le ..
  have he : (⟨f.val-a.val,by omega⟩ : Fin (n+1)) = preferredY n (μ : Measure ℝᵒᵈ) b d := by
    apply Fin.ext
    change f.val-(f.val-c)=c
    omega
  have hpreferred : endpointNegMean n ⟨f.val-a.val,by omega⟩ (μ : Measure ℝᵒᵈ) b d ≤ A := by
    rw [he]
    have h := preferred_le_timeScale_sub n n le_rfl (μ : Measure ℝᵒᵈ) b d
    exact (preferredY_spec n (μ : Measure ℝᵒᵈ) b d).le.trans (h.trans (by linarith))
  have hfree' := @timeScale_free_pos n (μ : Measure ℝᵒᵈ) hdual hμ' b d hfree
  have hr0 : 0 ≤ r := measureReal_nonneg
  change r ≤ _
  rcases eq_or_lt_of_le hr0 with hrz | hr
  · rw [← hrz]
    positivity
  · have hfixed := @farUnion_to_fixed_endpoint n f a haf (μ : Measure ℝᵒᵈ) hdual hμ' b d A (η*A) r hA hr
      hpreferred hfree' (le_rfl : r ≤ M.real (farUnion n f b d (η*A)))
    have hmean := conditionB_endpointNegMean_from_good f μ hμ d (η*A+2*A+4*A/r) (r/4)
      (by positivity) (by positivity) hfixed
    have hcLower := @right_cost_outside_band n f.val (Nat.le_of_lt_succ f.isLt) (μ : Measure ℝᵒᵈ) hdual hμ' b d K hK.le hfree hcf
    change (K-1)*A*((f.val:ℝ)-c)/(W:ℝ) ≤ _ at hcLower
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

#print axioms conditionB_farUnion_probability
end KpzJumpAudit.FiniteLPP
