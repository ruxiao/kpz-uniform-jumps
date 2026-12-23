import SpatialGrid

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- Quantitative lower tail. No independence between the mesh cells is needed. -/
theorem uniform_spatial_lower_tail (u v : ℝ) (huv : u ≤ v) :
    ∃ K : ℝ, 0 < K ∧ ∀ F : UniformBusemannFamily, ∀ (t i : ℤ) (L : ℕ), 0 < L →
      ∀ (a b : ℝ), u ≤ a → a ≤ b → b ≤ v → ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, 0 < n →
      K * r * n ≤ (b-a)*Real.sqrt L →
      ((n:ℝ)*(1-2*Real.exp (-r)) ≤ ∫ ω, spaceCount F t i L a b ω ∂iid uniformWeights) ∧
      (iid uniformWeights).real {ω | spaceCount F t i L a b ω < (n:ℝ)/2} ≤
        4*Real.exp (-r) := by
  obtain ⟨C,hC,h⟩ := spaceInc_compact_moment u v huv
  refine ⟨2*Real.exp 1*C,by positivity,?_⟩
  intro F t i L hL a b hua hab hbv r hr n hn hsep
  let δ := (b-a)/(n:ℝ)
  let z := fun j : ℕ => a+(j:ℝ)*δ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hn'.le
  have hz : Monotone z := fun j k hjk =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hd) _
  have hz0 : z 0 = a := by simp [z]
  have hzn : z n = b := by unfold z δ; field_simp; ring
  have hj : ∀ j ≤ n, z j ∈ Icc u v := by
    intro j hnj
    have hjl := hz (Nat.zero_le j)
    have hjr := hz hnj
    rw [hz0] at hjl
    rw [hzn] at hjr
    exact ⟨hua.trans hjl,hjr.trans hbv⟩
  have hs : ∀ᵐ ω ∂iid uniformWeights, LocalJumpStep (spaceInc F t i L ω) :=
    F.slopeRight_all.mono fun _ hω => hω.1 _ _
  have hsr : 0 < r := zero_lt_one.trans_le hr
  have hδ : 2 * Real.exp 1 * (C*r*Real.sqrt L) ≤ δ * L := by
    apply le_of_mul_le_mul_right _ hn'
    have hl' := mul_le_mul_of_nonneg_right hsep (Real.sqrt_nonneg L)
    rw [mul_assoc (b-a), Real.mul_self_sqrt hl.le] at hl'
    calc
      _ = (2 * Real.exp 1 * C * r * n) * Real.sqrt L := by ring
      _ ≤ _ := hl'
      _ = _ := by unfold δ; field_simp
  have he : ∀ j < n, (iid uniformWeights).real
      {ω | spaceInc F t i L ω (z j) = spaceInc F t i L ω (z (j+1))} ≤ 2*Real.exp (-r) := by
    intro j hjn
    refine space_no_change _ (spaceInc F t i L) hr (by positivity : 0 < C*r*Real.sqrt L)
      (l := (L:ℝ)) ?_ (h F _ (hj j hjn.le) t i L hL r hr) (h F _ (hj _ hjn) t i L hL r hr)
    rw [show z (j+1) - z j = δ by simp only [z,Nat.cast_add,Nat.cast_one]; ring]
    exact hδ
  have hc : ∀ᵐ ω ∂iid uniformWeights,
      ((jumpPoints (spaceInc F t i L ω) (z 0) (z n)).ncard:ℝ) ≤ spaceCount F t i L a b ω := by
    rw [hz0,hzn]
    exact ae_of_all _ fun _ => le_rfl
  obtain ⟨h₁,h₂⟩ := spatial_grid_bound _ _ (spaceInc_measurable F t i L) hs z hz n hn _
    he _ hc (spaceCount_integrable F t i L hab)
  exact ⟨h₁,h₂.trans (le_of_eq (by ring))⟩

/-- The lower half of the square-root order of the mean, uniformly in
the slope interval and both space-time coordinates. -/
theorem uniform_spatial_mean_lower (u v : ℝ) (huv : u ≤ v) :
    ∃ K : ℝ, 0 < K ∧ ∀ F : UniformBusemannFamily, ∀ (t i : ℤ) (L : ℕ), 0 < L →
      ∀ (a b : ℝ), u ≤ a → a ≤ b → b ≤ v → K ≤ (b-a)*Real.sqrt L →
      (b-a)*Real.sqrt L / K ≤ ∫ ω, spaceCount F t i L a b ω ∂iid uniformWeights := by
  obtain ⟨K,hK,h⟩ := uniform_spatial_lower_tail u v huv
  refine ⟨16*K, by positivity, ?_⟩
  intro F t i L hL a b hua hab hbv hlarge
  let x := (b-a)*Real.sqrt L
  let n := ⌊x/(4*K)⌋₊
  have hx : 16*K ≤ x := hlarge
  have h4 : 0 < 4*K := by positivity
  have hne : x/(4*K) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hge : 4 ≤ x/(4*K) := (le_div_iff₀ h4).mpr (by linarith only [hx])
  have hn : 0 < n := by
    have : (0:ℝ) < n := by linarith only [hne,hge]
    exact_mod_cast this
  have hn' : (n:ℝ) ≤ x/(4*K) := Nat.floor_le (by linarith only [hge])
  have hfit : K*4*n ≤ x := by linarith only [(le_div_iff₀ h4).mp hn']
  have hh := (h F t i L hL a b hua hab hbv 4 (by norm_num) n hn hfit).1
  refine le_trans ?_ hh
  have hex : Real.exp (-4) ≤ 1/4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 4])
  calc
    _ = (x / (4*K))/4 := by unfold x; ring
    _ ≤ (n:ℝ)/2 := by linarith only [hne,hge]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hex (Nat.cast_nonneg (α := ℝ) n)]

theorem uniform_spatial_result :
    ∃ F : UniformBusemannFamily,
      (∀ d, BusemannLimit uniformWeights (uniformContact d) (F.slopeRight d)) ∧
      (∀ᵐ ω ∂iid uniformWeights, ∀ t i L, LocalJumpStep (spaceInc F t i L ω)) ∧
      ∀ u v : ℝ, u ≤ v → ∃ K : ℝ, 0 < K ∧
        ∀ (t i : ℤ) (L : ℕ), 0 < L → ∀ (a b : ℝ), u ≤ a → a ≤ b → b ≤ v →
        K ≤ (b-a)*Real.sqrt L →
        (b-a)*Real.sqrt L / K ≤ ∫ ω, spaceCount F t i L a b ω ∂iid uniformWeights := by
  obtain ⟨F,_,_,_,_,_,_,_,_,_,_,hdir,_,_⟩ := uniform_jump_theorem
  refine ⟨F,fun d => (hdir d).1, ?_, ?_⟩
  · filter_upwards [F.slopeRight_all] with ω hω t i L
    exact hω.1 _ _
  · intro u v huv
    obtain ⟨K,hK,h⟩ := uniform_spatial_mean_lower u v huv
    exact ⟨K,hK,h F⟩

#print axioms uniform_spatial_lower_tail
#print axioms uniform_spatial_mean_lower
#print axioms uniform_spatial_result
end KpzJumpAudit.FiniteLPP

