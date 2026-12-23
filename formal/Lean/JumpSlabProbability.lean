import JumpSlabCover

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem conditionB_nonpositive_all (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∀ n, freeMean n (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d ≤ 0 := by
  intro n
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have h := freeMean_nonpositive_stationary μ hμ (label μ d) (mean_lt_label hμ d) n
  rw [show label μ d-price μ (label μ d)=d from slope_label hμ d,price_label hμ d] at h
  exact h

/-- Actual uniform-in-start upper bound for a rightward far path in a
slab. The event uses the entire common array and arbitrary maximizing
endpoint and starting point. k counts only the number of true-width
windows needed to cover the starting interval. -/
theorem conditionB_slabRight_probability (n m k : ℕ) (f : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d η D K z : ℝ) (hη : 0≤η) (hD : 1≤D) (hK : 3≤K) (hz : 4*(K+1)≤z)
    (hm : let b := LPP.Landscape.intercept (simplex μ) d
      m+1≤k*timeWidth n (μ : Measure ℝᵒᵈ) b d K)
    (hf : let b := LPP.Landscape.intercept (simplex μ) d
      D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ)≤f.val-preferredPos n (μ : Measure ℝᵒᵈ) b d) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    let C := Real.exp (1/2)*4*(23+|b|+|d|)
    (Measure.infinitePi (fun _ : Site (n+m) => (μ : Measure ℝᵒᵈ))).real
      (slabRightUnion n m f b d (η*A)) ≤
      2*(k*(8/z)+2*(C*(4*(η+2+z)+8))/((K-1)*D)+Real.sqrt (64*C/((K-1)*D))) := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only at hm hf ⊢
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale n (μ : Measure ℝᵒᵈ) b d
  let c := preferredY n (μ : Measure ℝᵒᵈ) b d
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ), 0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ, w ∈ Icc (0:ℝ) 1
    rw [← hμ.support]; exact Measure.support_mem_ae
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one n _ b d)
  have hc : endpointNegMean n c (μ : Measure ℝᵒᵈ) b d≤A := by
    have h := preferred_le_timeScale_sub n n le_rfl (μ : Measure ℝᵒᵈ) b d
    exact (preferredY_spec n (μ : Measure ℝᵒᵈ) b d).le.trans (h.trans (by linarith))
  change D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ)≤(f.val:ℝ)-c.val at hf
  have hcf : c.val≤f.val := by
    have hnon : 0 ≤ D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ) := by positivity
    exact_mod_cast (show (c.val:ℝ)≤f.val by change (c.val:ℝ)≤f.val; linarith only [hf,hnon])
  have hp := @slabRightUnion_comparison n m f c hcf (μ : Measure ℝᵒᵈ) hd hμ' b d A (η*A) (z*A) hA hc
  have hg := @slabFreeHigh_cover_probability n m k (μ : Measure ℝᵒᵈ) hd hμ' b d K z hK hz (conditionB_nonpositive_all μ hμ d) hm
  have hv := conditionB_farUnion_probability f μ hμ d (η+2+z) D K (by linarith) hD (by linarith) hf
  have he : η*A+2*A+z*A=(η+2+z)*A := by ring
  rw [he,@farRightLocal_law n f (μ : Measure ℝᵒᵈ) hd b d ((η+2+z)*A)] at hp
  dsimp only [b,A] at hp hg hv ⊢
  have hsum := add_le_add hg hv
  have hh := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hp
  apply hh.trans
  have H := mul_le_mul_of_nonneg_right hsum (by norm_num : (0:ℝ)≤2)
  exact H.trans_eq (by ring)

#print axioms conditionB_slabRight_probability
theorem conditionB_slabLeft_probability (n m k : ℕ) (f : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d η D K z : ℝ) (hη : 0≤η) (hD : 1≤D) (hK : 3≤K) (hz : 4*(K+1)≤z)
    (hm : let b := LPP.Landscape.intercept (simplex μ) d
      m+1≤k*timeWidth n (μ : Measure ℝᵒᵈ) b d K)
    (hf : let b := LPP.Landscape.intercept (simplex μ) d
      D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ)≤(preferredPos n (μ : Measure ℝᵒᵈ) b d:ℝ)-f.val) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    let C := Real.exp (1/2)*4*(23+|b|+|d|)
    (Measure.infinitePi (fun _ : Site (n+m) => (μ : Measure ℝᵒᵈ))).real
      (slabLeftUnion n m f b d (η*A)) ≤
      2*(k*(8/z)+2*(C*(4*(η+2+z)+8))/((K-1)*D)+Real.sqrt (64*C/((K-1)*D))) := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only at hm hf ⊢
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale n (μ : Measure ℝᵒᵈ) b d
  let c := preferredY n (μ : Measure ℝᵒᵈ) b d
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ), 0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ, w ∈ Icc (0:ℝ) 1
    rw [← hμ.support]; exact Measure.support_mem_ae
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one n _ b d)
  have hc : endpointNegMean n c (μ : Measure ℝᵒᵈ) b d≤A := by
    have h := preferred_le_timeScale_sub n n le_rfl (μ : Measure ℝᵒᵈ) b d
    exact (preferredY_spec n (μ : Measure ℝᵒᵈ) b d).le.trans (h.trans (by linarith))
  change D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ)≤(c.val:ℝ)-f.val at hf
  have hfc : f.val≤c.val := by
    have hnon : 0 ≤ D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ) := by positivity
    exact_mod_cast (show (f.val:ℝ)≤c.val by change (f.val:ℝ)≤c.val; linarith only [hf,hnon])
  have hp := @slabLeftUnion_comparison n m f c hfc (μ : Measure ℝᵒᵈ) hd hμ' b d A (η*A) (z*A) hA hc
  have hg := @slabFreeHigh_cover_probability n m k (μ : Measure ℝᵒᵈ) hd hμ' b d K z hK hz (conditionB_nonpositive_all μ hμ d) hm
  have hv := conditionB_farLeftUnion_probability f μ hμ d (η+2+z) D K (by linarith) hD (by linarith) hf
  have he : η*A+2*A+z*A=(η+2+z)*A := by ring
  rw [he] at hp
  dsimp only [b,A] at hp hg hv ⊢
  have hsum := add_le_add hg hv
  have hh := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hp
  apply hh.trans
  have H := mul_le_mul_of_nonneg_right hsum (by norm_num : (0:ℝ)≤2)
  exact H.trans_eq (by ring)

#print axioms conditionB_slabLeft_probability
end KpzJumpAudit.FiniteLPP
