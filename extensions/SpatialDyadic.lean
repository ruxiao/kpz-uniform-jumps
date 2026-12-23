import SpatialDensity
import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- Adding a nondecreasing profile cannot cancel a jump. -/
private theorem spatial_jump_preserved {f g h : ℝ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hh : LocalJumpStep h)
    (he : ∀ d, h d = g d + f d) (d : ℝ) (hd : ¬ContinuousAt f d) :
    ¬ContinuousAt h d := by
  intro hc
  apply hd
  refine (continuousAt_const (y := f d)).congr_of_eventuallyEq ?_
  filter_upwards [hh.locally_constant hc] with y hy
  rw [he,he] at hy
  rcases le_total y d with hle|hle
  · linarith only [hy,hf hle,hg hle]
  · linarith only [hy,hf hle,hg hle]

/-- Simultaneous monotonicity under extending the segment to the right. -/
theorem uniform_spatial_jump_mono (F : UniformBusemannFamily) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ (t i : ℤ),
      (∀ L, Monotone (spaceInc F t i L ω)) ∧
      (Monotone fun L => {d | ¬ContinuousAt (spaceInc F t i L ω) d}) ∧
      ∀ a b : ℝ, Monotone fun L => spaceCount F t i L a b ω := by
  filter_upwards [F.pairVersion_all false,spaceInc_height F] with ω hs he t i
  let x := fun L : ℕ => -(site (i+L) t)
  have step (L : ℕ) (d : ℝ) :
      spaceInc F t i (L+1) ω d = F.JRight (x (L+1)) ω d + spaceInc F t i L ω d := by
    have hx : x (L+1) + (1,-1) = x L := by
      ext <;> simp [x,site] <;> omega
    have hj : F.slopeRight d ω (x (L+1)) (x (L+1)+(1,-1)) =
        F.JRight (x (L+1)) ω d := (hs.2 d).2 _
    rw [hx] at hj
    rw [← hj]
    exact ((hs.2 d).1.cocycle (x (L+1)) (x L) (-(site i t))).symm
  have hmono (L : ℕ) : Monotone (spaceInc F t i L ω) := by
    induction L with
    | zero =>
      intro a b _
      rw [he,he]
      simp
    | succ L ih =>
      intro a b hab
      rw [step,step]
      exact add_le_add (F.JRight_mono _ _ hab) (ih hab)
  have hj : Monotone fun L => {d | ¬ContinuousAt (spaceInc F t i L ω) d} := by
    apply monotone_nat_of_le_succ
    intro L d hd
    exact spatial_jump_preserved (hmono L) (F.JRight_mono _ _) (hs.1 _ _) (step L) d hd
  refine ⟨hmono,hj,?_⟩
  intro a b m n hmn
  have hsub : jumpPoints (spaceInc F t i m ω) a b ⊆ jumpPoints (spaceInc F t i n ω) a b :=
    fun _ h => ⟨h.1,hj hmn h.2⟩
  have hstep : LocalJumpStep (spaceInc F t i n ω) := hs.1 _ _
  unfold spaceCount
  exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (hstep.jumps a b))
/-- The first Borel--Cantelli lemma in the real-valued convention for
probabilities used in the spatial tail estimate. -/
private theorem dyadic_borel_cantelli {Ω : Type*} [MeasurableSpace Ω]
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
private theorem dyadic_mesh_ready {K w : ℝ} (hK : 0 < K) (hw : 0 < w) :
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
theorem uniform_spatial_dyadic_fixed (u v : ℝ) (huv : u ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : UniformBusemannFamily, ∀ (t i : ℤ) (a b : ℝ),
      u ≤ a → a < b → b ≤ v →
      ∀ᵐ ω ∂iid uniformWeights, ∀ᶠ L : ℕ in atTop,
        c * (b-a) * Real.sqrt ((2^L:ℕ):ℝ) / Real.log ((L:ℝ)+1) ≤ spaceCount F t i (2^L) a b ω := by
  obtain ⟨K,hK,h⟩ := uniform_spatial_lower_tail u v huv
  refine ⟨1/(8*K),by positivity,?_⟩
  intro F t i a b hua hab hbv
  let E := fun L : ℕ => {ω | spaceCount F t i (2^L) a b ω <
    (1/(8*K)) * (b-a) * Real.sqrt ((2^L:ℕ):ℝ) / Real.log ((L:ℝ)+1)}
  have hE : ∀ᶠ L : ℕ in atTop,
      (iid uniformWeights).real (E L) ≤ 4*((L:ℝ)^2)⁻¹ := by
    filter_upwards [dyadic_mesh_ready hK (sub_pos.mpr hab)] with L hready
    obtain ⟨hL,hlog,hsize⟩ := hready
    let r := Real.log (L:ℝ) + Real.log (L:ℝ)
    let x := (b-a)*Real.sqrt ((2^L:ℕ):ℝ) / (K*r)
    let n := ⌊x⌋₊
    have hLr : (0:ℝ) < L := by exact_mod_cast hL
    have hpos : 0 < Real.log (L:ℝ) := zero_lt_one.trans_le hlog
    have hr : 1 ≤ r := by unfold r; linarith only [hlog]
    have hx : 2 ≤ x := by
      refine hsize.trans (div_le_div_of_nonneg_right ?_ (mul_pos hK (zero_lt_one.trans_le hr)).le)
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (sub_nonneg.mpr hab.le)
      exact Nat.cast_le.mpr (Nat.lt_two_pow_self (n := L)).le
    have he : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hn : 0 < n := by
      have hn' : (0:ℝ) < n := by linarith only [hx,he]
      exact_mod_cast hn'
    have hfit : K*r*n ≤ (b-a)*Real.sqrt ((2^L:ℕ):ℝ) := by
      rw [mul_comm (K*r)]
      exact (le_div_iff₀ (mul_pos hK (zero_lt_one.trans_le hr))).mp
        (Nat.floor_le (show 0 ≤ x by linarith only [hx]))
    have hlevel : (1/(8*K))*(b-a)*Real.sqrt ((2^L:ℕ):ℝ) / Real.log ((L:ℝ)+1) ≤ (n:ℝ)/2 := by
      have hlog' : Real.log (L:ℝ) ≤ Real.log ((L:ℝ)+1) :=
        Real.log_le_log hLr (by linarith)
      calc
        _ ≤ (1/(8*K))*(b-a)*Real.sqrt ((2^L:ℕ):ℝ) / Real.log (L:ℝ) :=
          div_le_div_of_nonneg_left (by have := sub_pos.mpr hab; positivity) hpos hlog'
        _ = x / 4 := by
          unfold x r
          rw [← two_mul]
          ring
        _ ≤ _ := by linarith only [he,hx]
    have ht := (h F t i (2^L) (by positivity) a b hua hab.le hbv r hr n hn hfit).2
    refine (measureReal_mono (s₁ := E L) (s₂ :=
      {ω | spaceCount F t i (2^L) a b ω < (n:ℝ)/2}) ?_).trans (ht.trans ?_)
    · intro ω hω
      change spaceCount F t i (2^L) a b ω <
        (1/(8*K)) * (b-a) * Real.sqrt ((2^L:ℕ):ℝ) / Real.log ((L:ℝ)+1) at hω
      exact lt_of_lt_of_le hω hlevel
    · unfold r
      rw [Real.exp_neg, Real.exp_add, Real.exp_log hLr, sq]
  filter_upwards [dyadic_borel_cantelli _ E hE] with ω hω
  filter_upwards [hω] with L hL
  exact le_of_not_gt hL

/-- One event of probability one works for every real subinterval of the
compact interval and every spatial translate. The onset may depend on
the array, the interval and the translate. -/
theorem uniform_spatial_dyadic (u v : ℝ) (huv : u ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : UniformBusemannFamily,
      ∀ᵐ ω ∂iid uniformWeights, ∀ (t i : ℤ) (a b : ℝ), u ≤ a → a < b → b ≤ v →
        ∀ᶠ L : ℕ in atTop,
          c * (b-a) * Real.sqrt ((2^L:ℕ):ℝ) / Real.log ((L:ℝ)+1) ≤ spaceCount F t i (2^L) a b ω := by
  obtain ⟨c,hc,h⟩ := uniform_spatial_dyadic_fixed u v huv
  refine ⟨c/2,by positivity,?_⟩
  intro F
  have hr : ∀ᵐ ω ∂iid uniformWeights, ∀ (t i : ℤ) (p q : ℚ),
      u ≤ (p:ℝ) → (p:ℝ) < q → (q:ℝ) ≤ v →
        ∀ᶠ L : ℕ in atTop, c * ((q:ℝ)-p) * Real.sqrt ((2^L:ℕ):ℝ) / Real.log ((L:ℝ)+1) ≤
          spaceCount F t i (2^L) p q ω := by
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
  have hsub : jumpPoints (spaceInc F t i (2^L) ω) p q ⊆ jumpPoints (spaceInc F t i (2^L) ω) a b :=
    fun _ hx => ⟨⟨hp.le.trans hx.1.1,hx.1.2.trans hq.le⟩,hx.2⟩
  have hj : LocalJumpStep (spaceInc F t i (2^L) ω) := hs.1 _ _
  have hcount : spaceCount F t i (2^L) p q ω ≤ spaceCount F t i (2^L) a b ω := by
    unfold spaceCount
    exact_mod_cast Set.ncard_le_ncard hsub (hj.jumps a b)
  refine le_trans ?_ (hL.trans hcount)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _)) (Real.log_nonneg (by simp))


/-- Interpolate from the last completed dyadic scale. The onset in L is
allowed to depend on the chosen interval, translate and sample. -/
theorem uniform_spatial_loglog (u v : ℝ) (huv : u ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : UniformBusemannFamily,
      ∀ᵐ ω ∂iid uniformWeights, ∀ (t i : ℤ) (a b : ℝ), u ≤ a → a < b → b ≤ v →
        ∀ᶠ L : ℕ in atTop, c * (b-a) * Real.sqrt L /
          Real.log (Real.log ((L:ℝ) + Real.exp (Real.exp 1))) ≤ spaceCount F t i L a b ω := by
  obtain ⟨c,hc,h⟩ := uniform_spatial_dyadic u v huv
  refine ⟨c/4,by positivity,?_⟩
  intro F
  filter_upwards [h F,uniform_spatial_jump_mono F] with ω hω hm t i a b hua hab hbv
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hω t i a b hua hab hbv)
  filter_upwards [eventually_ge_atTop (2^(max J 8):ℕ)] with L hL
  let j := Nat.log 2 L
  have hjo : max J 8 ≤ j := Nat.le_log_of_pow_le (by norm_num) hL
  have hj : (8:ℝ) ≤ j := by exact_mod_cast (le_max_right J 8).trans hjo
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hlow : 2^j ≤ L := Nat.pow_log_le_self 2 hl.ne'
  have hhi : (L:ℝ) ≤ ((2^j:ℕ):ℝ)*2 := by
    have ht : L ≤ 2^j * 2 := by
      rw [← pow_succ]
      exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L).le
    exact_mod_cast ht
  have hsq : Real.sqrt L ≤ 2 * Real.sqrt ((2^j:ℕ):ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hhi, Nat.cast_nonneg (α := ℝ) (2^j)]
  let y := (L:ℝ) + Real.exp (Real.exp 1)
  have hy : (2:ℝ)^j ≤ y := by
    have h' : (2:ℝ)^j ≤ L := by exact_mod_cast hlow
    exact h'.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h' := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h'
    linarith
  have hy' : (j:ℝ)/2 ≤ Real.log y := by
    have h' := Real.log_le_log (by positivity) hy
    rw [Real.log_pow] at h'
    linarith only [h',mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) j)]
  have hyy : (j:ℝ)+1 ≤ (Real.log y)^2 := by
    nlinarith only [hj,hy',mul_nonneg (sub_nonneg.mpr hy')
      (show 0 ≤ Real.log y+(j:ℝ)/2 by linarith only [hj,hy'])]
  have hden : Real.log ((j:ℝ)+1) ≤ 2*Real.log (Real.log y) := by
    have hh := Real.log_le_log (by positivity) hyy
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have hpos : 0 < Real.log ((j:ℝ)+1) := Real.log_pos (by linarith only [hj])
  have hpos' : 0 < Real.log (Real.log y) := by linarith only [hden,hpos]
  have hp := sub_pos.mpr hab
  have hdy := hJ j ((le_max_left J 8).trans hjo)
  refine le_trans ?_ (hdy.trans ((hm t i).2.2 a b hlow))
  apply (div_le_div_iff₀ hpos' hpos).mpr
  calc
    _ ≤ c/4 * (b-a) * (2*Real.sqrt ((2^j:ℕ):ℝ)) *
        (2*Real.log (Real.log y)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hden hpos.le (by positivity)
    _ = _ := by ring

#check uniform_spatial_jump_mono
#print axioms uniform_spatial_jump_mono
#check uniform_spatial_dyadic_fixed
#print axioms uniform_spatial_dyadic_fixed
#check uniform_spatial_dyadic
#print axioms uniform_spatial_dyadic
#check uniform_spatial_loglog
#print axioms uniform_spatial_loglog
end KpzJumpAudit.FiniteLPP
