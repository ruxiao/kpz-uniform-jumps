import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KpzJumpAudit

/-- An integrable one-sided envelope outside rare events yields L1
convergence for nonnegative random variables with deterministic
linear-size bounds. Exceptional events need not be nested. -/
theorem L1_of_rare_upper_envelope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ→Ω→ℝ) (Y G : Ω→ℝ) (K : ℕ→ℝ) (E : ℕ→Set Ω)
    (hX : ∀ n,Measurable (X n)) (hY : Measurable Y) (hG : Measurable G)
    (hiY : Integrable Y P) (hiG : Integrable G P)
    (hYG : ∀ᵐ s ∂P,0≤Y s ∧ Y s≤G s)
    (hE : ∀ n,MeasurableSet (E n))
    (hbound : ∀ᶠ n in atTop,∀ᵐ s ∂P,0≤X n s ∧ X n s≤K n)
    (hbad : ∀ᶠ n in atTop,∀ᵐ s ∂P,G s<X n s→s∈E n)
    (hrare : Tendsto (fun n=>K n*P.real (E n)) atTop (𝓝 0))
    (hlim : ∀ᵐ s ∂P,Tendsto (fun n=>X n s) atTop (𝓝 (Y s))) :
    Tendsto (fun n=>∫ s,|X n s-Y s| ∂P) atTop (𝓝 0) := by
  let Z (n : ℕ) (s : Ω) := min (max 0 (X n s)) (max 0 (G s))
  have hmZ (n : ℕ) : Measurable (Z n) :=
    (measurable_const.max (hX n)).min (measurable_const.max hG)
  have hzlim : ∀ᵐ s ∂P,Tendsto (fun n=>Z n s) atTop (𝓝 (Y s)) := by
    filter_upwards [hlim,hYG] with s hs hy
    have H := ((tendsto_const_nhds (x:=(0:ℝ))).max hs).min (tendsto_const_nhds (x:=max 0 (G s)))
    have he : min (max 0 (Y s)) (max 0 (G s))=Y s := by
      rw [max_eq_right hy.1,max_eq_right (hy.1.trans hy.2),min_eq_left hy.2]
    rwa [he] at H
  have hZnorm (n : ℕ) (s : Ω) : |Z n s|≤|G s| := by
    have h0 : 0≤Z n s := le_min (le_max_left _ _) (le_max_left _ _)
    rw [abs_of_nonneg h0]
    exact (min_le_right _ _).trans (max_le (abs_nonneg _) (le_abs_self _))
  have hiZ (n : ℕ) : Integrable (Z n) P :=
    hiG.abs.mono' (hmZ n).aestronglyMeasurable (ae_of_all _ fun s=>by simpa [Real.norm_eq_abs] using hZnorm n s)
  have hDc : Tendsto (fun n=>∫ s,|Z n s-Y s| ∂P) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence
      (μ:=P) (F:=fun n s=>|Z n s-Y s|) (f:=fun _=>0) (fun s=>|G s|+|Y s|)
      (fun n=>(continuous_abs.measurable.comp ((hmZ n).sub hY)).aestronglyMeasurable)
      (hiG.abs.add hiY.abs)
      (fun n=>ae_of_all _ fun s=>by
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub _ _).trans (add_le_add_left (hZnorm n s) _))
      (by
        filter_upwards [hzlim] with s hs
        simpa using (hs.sub (tendsto_const_nhds (x:=Y s))).abs)
    simpa using H
  have hsmall : ∀ᶠ n in atTop,(∫ s,|X n s-Y s| ∂P)≤
      (∫ s,|Z n s-Y s| ∂P)+K n*P.real (E n) := by
    filter_upwards [hbound,hbad] with n hb hbad'
    have hk : 0≤K n := by obtain ⟨s,hs⟩ := hb.exists;exact hs.1.trans hs.2
    have hiX : Integrable (X n) P :=
      (integrable_const (K n)).mono' (hX n).aestronglyMeasurable (by
        filter_upwards [hb] with s hs
        simpa [Real.norm_eq_abs,abs_of_nonneg hs.1] using hs.2)
    have hpt : ∀ᵐ s ∂P, |X n s-Z n s|≤(E n).indicator (fun _=>K n) s := by
      filter_upwards [hb,hbad'] with s hs hb'
      have hZ : Z n s≤X n s := by unfold Z;rw [max_eq_right hs.1];exact min_le_left _ _
      rw [abs_of_nonneg (sub_nonneg.mpr hZ)]
      by_cases he : s∈E n
      · rw [indicator_of_mem he]
        have h0 : 0≤Z n s := le_min (le_max_left _ _) (le_max_left _ _)
        linarith only [hs.2,h0]
      · rw [indicator_of_notMem he]
        have hg : X n s≤G s := le_of_not_gt fun H=>he (hb' H)
        have hz : Z n s=X n s := by unfold Z;rw [max_eq_right hs.1,min_eq_left (hg.trans (le_max_right _ _))]
        rw [hz,sub_self]
    have hdiff := integral_mono_ae (hiX.sub (hiZ n)).abs ((integrable_const (K n)).indicator (hE n)) hpt
    rw [integral_indicator (hE n),setIntegral_const,smul_eq_mul,mul_comm] at hdiff
    have htri := integral_mono ((hiX.sub hiY).abs) (((hiX.sub (hiZ n)).abs).add (((hiZ n).sub hiY).abs))
      (fun s=>by exact (abs_sub_le (X n s) (Z n s) (Y s)))
    change (∫ s,|X n s-Y s| ∂P)≤∫ s,|X n s-Z n s|+|Z n s-Y s| ∂P at htri
    change (∫ s,|X n s-Z n s| ∂P)≤_ at hdiff
    rw [integral_add (f:=fun s=>|X n s-Z n s|) (g:=fun s=>|Z n s-Y s|) ((hiX.sub (hiZ n)).abs) (((hiZ n).sub hiY).abs)] at htri
    linarith only [htri,hdiff]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hDc.add hrare) (Eventually.of_forall fun n=>integral_nonneg fun s=>abs_nonneg _) hsmall

#print axioms L1_of_rare_upper_envelope
end KpzJumpAudit
