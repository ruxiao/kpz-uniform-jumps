import JumpAgeWindow

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem event_moment_transfer {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (M : Measure Ω) [IsProbabilityMeasure M] (H : Set Ω) (hH : MeasurableSet H)
    (E : J → Set Ω) (hE : ∀ j, MeasurableSet (E j)) (g : Ω → Ω) (hg : MeasurePreserving g M M)
    (Y : Ω → ℕ) (hY : Measurable Y) (A : ℕ) (ha : ∀ ω, Y ω ≤ A)
    (p : ℕ) (K u : ℝ) (hu : 1 ≤ u)
    (h : ∀ᵐ ω ∂M, (Finset.univ.filter fun j => g ω ∈ E j).card ≤ Y ω)
    (hm : (∫ ω, (Y ω : ℝ)^(2*p+1) ∂M) ≤ K) :
    (∑ j, M.real (H ∩ E j)) ≤ u*M.real H + K/u^(2*p) := by
  let S := g ⁻¹' H
  let T := fun j => g ⁻¹' (H ∩ E j)
  let Z := fun j => (T j).indicator (fun _ => (1:ℝ))
  have hS : MeasurableSet S := hH.preimage hg.measurable
  have hT (j : J) : MeasurableSet (T j) := (hH.inter (hE j)).preimage hg.measurable
  have hZ (j : J) : Integrable (Z j) M := (integrable_const _).indicator (hT j)
  have hY' : Integrable (fun ω => (Y ω : ℝ)^(2*p+1)) M := by
    refine Integrable.mono' (integrable_const ((A:ℝ)^(2*p+1)))
      ((measurable_of_countable (fun i : ℕ => (i:ℝ)^(2*p+1))).comp hY).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha ω) _
  have hu' : 0 < u := by linarith
  have hi : (fun ω => ∑ j, Z j ω) ≤ᵐ[M]
      fun ω => S.indicator (fun _ => u) ω + (Y ω:ℝ)^(2*p+1)/u^(2*p) := by
    filter_upwards [h] with ω hω
    by_cases hs : g ω ∈ H
    · rw [Set.indicator_of_mem (show ω ∈ S from hs)]
      have ht : ∑ j, Z j ω ≤ (Y ω:ℝ) := by
        have hc : ((Finset.univ.filter fun j => g ω ∈ E j).card:ℝ) ≤ Y ω := by exact_mod_cast hω
        rw [Finset.card_filter] at hc
        push_cast at hc
        simpa only [Z,T,Set.indicator,Set.mem_preimage,Set.mem_inter_iff,hs,true_and] using hc
      by_cases hy : (Y ω : ℝ) ≤ u
      · exact (ht.trans hy).trans (le_add_of_nonneg_right (by positivity))
      · refine ht.trans ((le_add_of_nonneg_left hu'.le).trans' ?_)
        apply (le_div_iff₀ (by positivity : 0 < u^(2*p))).mpr
        rw [pow_succ,mul_comm _ (↑(Y ω):ℝ)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu'.le (le_of_not_ge hy) _) (by positivity)
    · have hz : ∀ j, Z j ω = 0 := fun j => Set.indicator_of_notMem
        (show ω ∉ T j from fun ht => hs ht.1) _
      rw [Finset.sum_eq_zero fun j _ => hz j, Set.indicator_of_notMem (show ω ∉ S from hs)]
      positivity
  calc
    _ = ∫ ω, ∑ j, Z j ω ∂M := by
      rw [integral_finsetSum _ (fun j _ => hZ j)]
      apply Finset.sum_congr rfl
      intro j _
      unfold Z
      rw [integral_indicator_const _ (hT j),smul_eq_mul,mul_one]
      exact (hg.measureReal_preimage (hH.inter (hE j)).nullMeasurableSet).symm
    _ ≤ ∫ ω, S.indicator (fun _ => u) ω + (Y ω:ℝ)^(2*p+1)/u^(2*p) ∂M :=
      integral_mono_ae (integrable_finsetSum _ fun j _ => hZ j)
        (((integrable_const u).indicator hS).add (hY'.div_const _)) hi
    _ ≤ _ := by
      rw [integral_add ((integrable_const u).indicator hS) (hY'.div_const _),
        integral_indicator_const _ hS,smul_eq_mul,integral_div,mul_comm _ u]
      unfold S
      rw [hg.measureReal_preimage hH.nullMeasurableSet]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hm (by positivity))

#print axioms event_moment_transfer
end KpzJumpAudit.FiniteLPP
