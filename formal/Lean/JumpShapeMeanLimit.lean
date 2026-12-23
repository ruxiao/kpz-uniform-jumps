import JumpMeanShape
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open MeasureTheory Set Filter Topology LPP.Shape
namespace KpzJumpAudit.FiniteLPP

def meanError (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : ℝ :=
  ∫ ω,shellError (fun _ hu => score ω 0 hu) (realShape μ) n ∂LPP.iid μ

theorem meanError_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    0≤meanError μ n := integral_nonneg fun _ => shellError_nonneg _ _ _

theorem meanError_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) :
    Tendsto (meanError μ) atTop (𝓝 0) := mean_uniform_shape hμ 0

theorem lattice_shape_simplex (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (n : ℕ) (hn : 0<n) (y : Fin (n+1)) :
    g μ (latticeEndpoint_nonneg n y)=(n:ℝ)*simplex μ (y.val/(n:ℝ)) := by
  have hr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hx : (0:ℝ)≤y.val/(n:ℝ) := by positivity
  have hy : y.val/(n:ℝ)≤1 := (div_le_iff₀ (by positivity : 0<(n:ℝ))).mpr (by rw [one_mul];exact_mod_cast (Nat.le_of_lt_succ y.isLt))
  have hG := realShape_smul hμ (n:ℝ) (by positivity) (y.val/(n:ℝ),1-y.val/(n:ℝ)) ⟨hx,sub_nonneg.mpr hy⟩
  have he : (n:ℝ) • (y.val/(n:ℝ),1-y.val/(n:ℝ)) =
      (((latticeEndpoint n y).1:ℝ),((latticeEndpoint n y).2:ℝ)) := by
    unfold latticeEndpoint LPP.site
    push_cast
    apply Prod.ext <;> simp [Prod.smul_mk] <;> field_simp
  rw [he,realShape_lattice hμ _ (latticeEndpoint_nonneg n y)] at hG
  exact hG

/-- Uniform bound on the actual expected antidiagonal endpoint
score by the already proved mean-uniform shape error of the upstream
i.i.d. model. Both arrival conventions were matched exactly. -/
theorem endpointMean_normalized_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (n : ℕ) (hn : 0<n) (y : Fin (n+1)) (b d : ℝ) :
    |endpointMean n y (μ : Measure ℝᵒᵈ) b d/(n:ℝ)-
      (simplex μ (y.val/(n:ℝ))-b-d*(y.val/(n:ℝ)))|≤meanError μ n := by
  let V := LPP.iid μ
  let u := latticeEndpoint n y
  let hu := latticeEndpoint_nonneg n y
  let G := g μ hu
  let E (ω : LPP.Site → ℝ) := shellError (fun _ hv => score ω 0 hv) (realShape μ) n
  let F (ω : LPP.Site → ℝ) := (LPP.passage ω hu-G)/n
  have hiE : Integrable E V := by
    refine Integrable.of_bound (measurable_shellError (realShape μ) 0 n).aestronglyMeasurable 1 ?_
    filter_upwards [hμ.ae_weights] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (shellError_nonneg _ _ _)]
    exact shellError_le_one hμ _ (realShape_lattice hμ) hw 0 n
  have hiF : Integrable F V := ((hμ.integrable_passage hu).sub (integrable_const G)).div_const _
  have hpoint (ω : LPP.Site → ℝ) : |F ω|≤E ω := by
    have hl : LPP.layer u=n := by unfold u latticeEndpoint;rw [LPP.layer_site]
    have h := le_shellError (fun _ hv => score ω 0 hv) (realShape μ) hu hl
    rw [realShape_lattice hμ u hu] at h
    simpa only [score,zero_add,F,G,E] using h
  have hM := integral_mono hiF hiE (fun ω => (le_abs_self _).trans (hpoint ω))
  have hN := integral_mono hiF.neg hiE (fun ω => (neg_le_abs _).trans (hpoint ω))
  change (∫ ω,F ω ∂V)≤meanError μ n at hM
  change (∫ ω,-F ω ∂V)≤meanError μ n at hN
  rw [integral_neg] at hN
  have hAbs : |∫ ω,F ω ∂V|≤meanError μ n := abs_le.mpr ⟨by linarith only [hN],hM⟩
  have hFint : (∫ ω,F ω ∂V)=(meanPassage μ hu-G)/n := by
    unfold F
    rw [integral_div,integral_sub (hμ.integrable_passage hu) (integrable_const G)]
    simp [meanPassage,V]
  rw [hFint] at hAbs
  rw [endpointMean_eq_shape_mean n y μ hμ b d]
  have he : (meanPassage μ hu-b*n-d*y.val)/(n:ℝ)-
      (simplex μ (y.val/(n:ℝ))-b-d*(y.val/(n:ℝ)))=(meanPassage μ hu-G)/(n:ℝ) := by
    unfold G hu
    rw [lattice_shape_simplex μ hμ n hn y]
    have hnr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp <;> ring
  rw [he]
  exact hAbs

/-- Mean shape at any sequence of endpoints with normalized displacement
converging to x, on multiples of a fixed slab length. -/
theorem endpointMean_scaled_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (T : ℕ) (hT : 0<T) (x b d : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (y : ∀ m : ℕ,Fin (m*T+1))
    (hy : Tendsto (fun m : ℕ => (y m).val/((m*T:ℕ):ℝ)) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => endpointMean (m*T) (y m) (μ : Measure ℝᵒᵈ) b d/(m:ℝ))
      atTop (𝓝 (T*(simplex μ x-b-d*x))) := by
  let z (m : ℕ) := (y m).val/((m*T:ℕ):ℝ)
  let f (m : ℕ) := endpointMean (m*T) (y m) (μ : Measure ℝᵒᵈ) b d/((m*T:ℕ):ℝ)
  let g (m : ℕ) := simplex μ (z m)-b-d*z m
  have hmt : Tendsto (fun m : ℕ => m*T) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hT) tendsto_id
  have he := (meanError_tendsto μ hμ).comp hmt
  have hnear : ∀ᶠ m : ℕ in atTop, |f m-g m|≤meanError μ (m*T) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact endpointMean_normalized_error μ hμ (m*T) (Nat.mul_pos hm hT) (y m) b d
  have hg : Tendsto g atTop (𝓝 (simplex μ x-b-d*x)) := by
    have hz : ∀ᶠ m in atTop,z m∈Icc (0:ℝ) 1 := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
      have hpos : 0<((m*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hm hT
      exact ⟨by unfold z;positivity,(div_le_iff₀ hpos).mpr (by rw [one_mul];exact_mod_cast (Nat.le_of_lt_succ (y m).isLt))⟩
    have hc := (continuousOn_simplex hμ x hx).tendsto
    have hwithin : Tendsto z atTop (𝓝[Icc (0:ℝ) 1] x) := tendsto_nhdsWithin_iff.mpr ⟨hy,hz⟩
    exact ((hc.comp hwithin).sub tendsto_const_nhds).sub (tendsto_const_nhds.mul hy)
  have hsub : Tendsto (fun m => f m-g m) atTop (𝓝 0) := by
    have hl : ∀ᶠ m in atTop, -(meanError μ (m*T))≤f m-g m := hnear.mono fun m h => (abs_le.mp h).1
    have hu : ∀ᶠ m in atTop, f m-g m≤meanError μ (m*T) := hnear.mono fun m h => (abs_le.mp h).2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using he.neg) he hl hu
  have hf : Tendsto f atTop (𝓝 (simplex μ x-b-d*x)) := by
    convert hsub.add hg using 1
    · funext m;ring
    · simp
  have hh' : Tendsto (fun m => (T:ℝ)*f m) atTop (𝓝 (T*(simplex μ x-b-d*x))) := tendsto_const_nhds.mul hf
  apply hh'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  unfold f
  push_cast
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hT' : (T:ℝ)≠0 := by exact_mod_cast hT.ne'
  field_simp

#print axioms endpointMean_scaled_limit
end KpzJumpAudit.FiniteLPP
