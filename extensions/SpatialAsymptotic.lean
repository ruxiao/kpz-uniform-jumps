import SpatialLower
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- The first Borel--Cantelli lemma in the real-valued convention for
probabilities used in the spatial tail estimate. -/
private theorem spatial_borel_cantelli {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω)
    (hE : ∀ᶠ L : ℕ in atTop, μ.real (E L) ≤ 4*((L:ℝ)^2)⁻¹) :
    ∀ᵐ ω ∂μ, ∀ᶠ L : ℕ in atTop, ω ∉ E L := by
  have hs : Summable (fun L : ℕ => μ.real (E L)) := by
    apply ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2:ℕ))).mul_left
      (4:ℝ)).of_norm_bounded_eventually_nat
    filter_upwards [hE] with L hL
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact hL
  apply ae_eventually_notMem
  have hreal (L : ℕ) : ENNReal.ofReal (μ.real (E L)) = μ (E L) :=
    ofReal_measureReal (measure_ne_top μ _)
  simpa only [hreal] using hs.tsum_ofReal_ne_top

/-- At level r = 2 log L the number of cells allowed by the spatial tail
estimate tends to infinity. We only need a lower bound of two. -/
private theorem spatial_mesh_ready {K w : ℝ} (hK : 0 < K) (hw : 0 < w) :
    ∀ᶠ L : ℕ in atTop, 0 < L ∧ 1 ≤ Real.log (L:ℝ) ∧
      2 ≤ w * Real.sqrt L / (K * (Real.log (L:ℝ) + Real.log (L:ℝ))) := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ))
  have hslow := (Real.tendsto_sqrt_atTop.comp ht).eventually
    (Real.isLittleO_log_id_atTop.bound (show 0 < w / (8*K) by positivity))
  filter_upwards [eventually_gt_atTop (0:ℕ), hlog, hslow] with L hL h₁ h₂
  change 1 ≤ Real.log (L:ℝ) at h₁
  change ‖Real.log (Real.sqrt L)‖ ≤ w / (8*K) * ‖Real.sqrt L‖ at h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.log_sqrt (Nat.cast_nonneg L), div_mul_eq_mul_div] at h₂
  have h₃ := (le_div_iff₀ (show 0 < 8*K by positivity)).mp ((le_abs_self _).trans h₂)
  refine ⟨hL,h₁,(le_div_iff₀ (mul_pos hK (by linarith only [h₁]))).mpr ?_⟩
  linarith only [h₃]

/-- A deterministic constant for all subintervals of a compact slope interval.
For the moment the exceptional null set is allowed to depend on the endpoints. -/
theorem uniform_spatial_asymptotic_fixed (u v : ℝ) (huv : u ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : UniformBusemannFamily, ∀ (t i : ℤ) (a b : ℝ),
      u ≤ a → a < b → b ≤ v →
      ∀ᵐ ω ∂iid uniformWeights, ∀ᶠ L : ℕ in atTop,
        c * (b-a) * Real.sqrt L / Real.log ((L:ℝ)+1) ≤ spaceCount F t i L a b ω := by
  obtain ⟨K,hK,h⟩ := uniform_spatial_lower_tail u v huv
  refine ⟨1/(8*K),by positivity,?_⟩
  intro F t i a b hua hab hbv
  let E := fun L : ℕ => {ω | spaceCount F t i L a b ω <
    (1/(8*K)) * (b-a) * Real.sqrt L / Real.log ((L:ℝ)+1)}
  have hE : ∀ᶠ L : ℕ in atTop,
      (iid uniformWeights).real (E L) ≤ 4*((L:ℝ)^2)⁻¹ := by
    filter_upwards [spatial_mesh_ready hK (sub_pos.mpr hab)] with L hready
    obtain ⟨hL,hlog,hsize⟩ := hready
    let r := Real.log (L:ℝ) + Real.log (L:ℝ)
    let x := (b-a)*Real.sqrt L / (K*r)
    let n := ⌊x⌋₊
    have hLr : (0:ℝ) < L := by exact_mod_cast hL
    have hpos : 0 < Real.log (L:ℝ) := zero_lt_one.trans_le hlog
    have hr : 1 ≤ r := by unfold r; linarith only [hlog]
    have hx : 2 ≤ x := hsize
    have he : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hn : 0 < n := by
      have hn' : (0:ℝ) < n := by linarith only [hx,he]
      exact_mod_cast hn'
    have hfit : K*r*n ≤ (b-a)*Real.sqrt L := by
      rw [mul_comm (K*r)]
      exact (le_div_iff₀ (mul_pos hK (zero_lt_one.trans_le hr))).mp
        (Nat.floor_le (show 0 ≤ x by linarith only [hx]))
    have hlevel : (1/(8*K))*(b-a)*Real.sqrt L / Real.log ((L:ℝ)+1) ≤ (n:ℝ)/2 := by
      have hlog' : Real.log (L:ℝ) ≤ Real.log ((L:ℝ)+1) :=
        Real.log_le_log hLr (by linarith)
      calc
        _ ≤ (1/(8*K))*(b-a)*Real.sqrt L / Real.log (L:ℝ) :=
          div_le_div_of_nonneg_left (by have := sub_pos.mpr hab; positivity) hpos hlog'
        _ = x / 4 := by
          unfold x r
          rw [← two_mul]
          ring
        _ ≤ _ := by linarith only [he,hx]
    have ht := (h F t i L hL a b hua hab.le hbv r hr n hn hfit).2
    refine (measureReal_mono (s₁ := E L) (s₂ :=
      {ω | spaceCount F t i L a b ω < (n:ℝ)/2}) ?_).trans (ht.trans ?_)
    · intro ω hω
      change spaceCount F t i L a b ω <
        (1/(8*K)) * (b-a) * Real.sqrt L / Real.log ((L:ℝ)+1) at hω
      exact lt_of_lt_of_le hω hlevel
    · unfold r
      rw [Real.exp_neg, Real.exp_add, Real.exp_log hLr, sq]
  filter_upwards [spatial_borel_cantelli _ E hE] with ω hω
  filter_upwards [hω] with L hL
  exact le_of_not_gt hL

/-- One event of probability one works for every real subinterval of the
compact interval and every spatial translate. The onset may depend on
the array, the interval and the translate. -/
theorem uniform_spatial_asymptotic (u v : ℝ) (huv : u ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : UniformBusemannFamily,
      ∀ᵐ ω ∂iid uniformWeights, ∀ (t i : ℤ) (a b : ℝ), u ≤ a → a < b → b ≤ v →
        ∀ᶠ L : ℕ in atTop,
          c * (b-a) * Real.sqrt L / Real.log ((L:ℝ)+1) ≤ spaceCount F t i L a b ω := by
  obtain ⟨c,hc,h⟩ := uniform_spatial_asymptotic_fixed u v huv
  refine ⟨c/2,by positivity,?_⟩
  intro F
  have hr : ∀ᵐ ω ∂iid uniformWeights, ∀ (t i : ℤ) (p q : ℚ),
      u ≤ (p:ℝ) → (p:ℝ) < q → (q:ℝ) ≤ v →
        ∀ᶠ L : ℕ in atTop, c * ((q:ℝ)-p) * Real.sqrt L / Real.log ((L:ℝ)+1) ≤
          spaceCount F t i L p q ω := by
    refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
    exact ae_all_iff.mpr fun hp => ae_all_iff.mpr fun hpq => ae_all_iff.mpr fun hq =>
      h F t i p q hp hpq hq
  filter_upwards [hr,F.slopeRight_all] with ω hω hs t i a b hua hab hbv
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (show a < (3*a+b)/4 by linarith only [hab])
  obtain ⟨q,hq',hq⟩ := exists_rat_btwn (show (a+3*b)/4 < b by linarith only [hab])
  have hpq : (p:ℝ) < q := by linarith only [hp',hq',hab]
  have hlen : c/2 * (b-a) ≤ c * ((q:ℝ)-p) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hp',hq']) hc.le
  filter_upwards [hω t i p q (hua.trans hp.le) hpq (hq.le.trans hbv)] with L hL
  have hsub : jumpPoints (spaceInc F t i L ω) p q ⊆ jumpPoints (spaceInc F t i L ω) a b :=
    fun _ hx => ⟨⟨hp.le.trans hx.1.1,hx.1.2.trans hq.le⟩,hx.2⟩
  have hj : LocalJumpStep (spaceInc F t i L ω) := hs.1 _ _
  have hcount : spaceCount F t i L p q ω ≤ spaceCount F t i L a b ω := by
    unfold spaceCount
    exact_mod_cast Set.ncard_le_ncard hsub (hj.jumps a b)
  refine le_trans ?_ (hL.trans hcount)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _)) (Real.log_nonneg (by simp))

/-- Deterministic positive constants for all nondegenerate real intervals,
on a single event for each version of the Busemann family. -/
theorem uniform_spatial_asymptotic_all :
    ∃ c : ℝ → ℝ → ℝ, (∀ a b, a < b → 0 < c a b) ∧
      ∀ F : UniformBusemannFamily, ∀ᵐ ω ∂iid uniformWeights,
        ∀ (t i : ℤ) (a b : ℝ), a < b → ∀ᶠ L : ℕ in atTop,
          c a b * Real.sqrt L / Real.log ((L:ℝ)+1) ≤ spaceCount F t i L a b ω := by
  choose C hC h using fun m : ℕ => uniform_spatial_asymptotic (-(m:ℝ)) (m:ℝ)
    (neg_le_self (Nat.cast_nonneg m))
  let M := fun a b : ℝ => ⌈max (-a) b⌉₊
  refine ⟨fun a b => C (M a b) * (b-a), fun a b hab =>
    mul_pos (hC _) (sub_pos.mpr hab),?_⟩
  intro F
  filter_upwards [ae_all_iff.mpr (fun m : ℕ => h m F)] with ω hω t i a b hab
  have hm : max (-a) b ≤ (M a b:ℝ) := Nat.le_ceil _
  obtain ⟨ha,hb⟩ := max_le_iff.mp hm
  exact hω (M a b) t i a b (by linarith only [ha]) hab hb

/-- Existence on the original uniform product space, including the
deterministic directional limits and common sample-path event. -/
theorem uniform_spatial_asymptotic_result :
    ∃ F : UniformBusemannFamily,
      (∀ d, BusemannLimit uniformWeights (uniformContact d) (F.slopeRight d)) ∧
      ∃ c : ℝ → ℝ → ℝ, (∀ a b, a < b → 0 < c a b) ∧
        ∀ᵐ ω ∂iid uniformWeights,
          (∀ t i L, LocalJumpStep (spaceInc F t i L ω)) ∧
          ∀ (t i : ℤ) (a b : ℝ), a < b → ∀ᶠ L : ℕ in atTop,
            c a b * Real.sqrt L / Real.log ((L:ℝ)+1) ≤ spaceCount F t i L a b ω := by
  obtain ⟨F,_⟩ := uniform_jump_theorem
  obtain ⟨c,hc,h⟩ := uniform_spatial_asymptotic_all
  refine ⟨F,fun d => F.pairVersion_limit false d,c,hc,?_⟩
  filter_upwards [F.slopeRight_all,h F] with ω hs hω
  exact ⟨fun _ _ _ => hs.1 _ _,hω⟩

#check uniform_spatial_asymptotic_fixed
#check uniform_spatial_asymptotic
#check uniform_spatial_asymptotic_all
#check uniform_spatial_asymptotic_result
#print axioms uniform_spatial_asymptotic_fixed
#print axioms uniform_spatial_asymptotic
#print axioms uniform_spatial_asymptotic_all
#print axioms uniform_spatial_asymptotic_result
end KpzJumpAudit.FiniteLPP
