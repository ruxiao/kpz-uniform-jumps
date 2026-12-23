import JumpMeanShape

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem arrival_vertex_inj {n : ℕ} {y : Fin (n+1)} (p : Path n y)
    {i j : ℕ} (hi : i<n) (hj : j<n) (h : vertex p (i+1)=vertex p (j+1)) : i=j := by
  have he := congrArg layer h
  rw [layer_vertex p _ (by omega),layer_vertex p _ (by omega)] at he
  omega

theorem endpointScore_mono_real {n : ℕ} (y : Fin (n+1)) (b d : ℝ)
    {ω ω' : Site n → ℝᵒᵈ}
    (h : ∀ v,OrderDual.ofDual (ω v)≤OrderDual.ofDual (ω' v)) :
    endpointScore y ω b d≤endpointScore y ω' b d := by
  apply (endpointScore_le_iff y ω b d _).mpr
  intro p
  have hprefix : prefixScore ω b d p n≤prefixScore ω' b d p n := by
    rw [prefix_plane _ _ _ _ _ le_rfl,prefix_plane _ _ _ _ _ le_rfl]
    exact sub_le_sub_right (sub_le_sub_right (Finset.sum_le_sum fun z _ => h (vertex p (z+1))) _) _
  exact hprefix.trans ((endpointScore_le_iff y ω' b d _).mp le_rfl p)

theorem path_resample_exact {n : ℕ} {y : Fin (n+1)} (p : Path n y)
    (ω : Site n → ℝᵒᵈ) (b d u : ℝ) (i : ℕ) (hi : i<n) :
    let v := vertex p (i+1)
    prefixScore (Function.update ω v (OrderDual.toDual u)) b d p n=
      prefixScore ω b d p n+u-OrderDual.ofDual (ω v) := by
  classical
  dsimp only
  let v := vertex p (i+1)
  let f (j : ℕ) := OrderDual.ofDual (ω (vertex p (j+1)))
  let g (j : ℕ) := OrderDual.ofDual (Function.update ω v (OrderDual.toDual u) (vertex p (j+1)))
  have hmem : i∈Finset.range n := Finset.mem_range.mpr hi
  have he : (∑ j ∈ (Finset.range n).erase i,g j)=(∑ j ∈ (Finset.range n).erase i,f j) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    have hne' : vertex p (j+1)≠v := fun H => hne (arrival_vertex_inj p (Finset.mem_range.mp hj') hi H)
    simp [f,g,Function.update_of_ne hne']
  have hg := Finset.sum_erase_add (s := Finset.range n) g hmem
  have hf := Finset.sum_erase_add (s := Finset.range n) f hmem
  have hgi : g i=u := by simp [g,v]
  rw [he,hgi] at hg
  rw [prefix_plane _ _ _ _ _ le_rfl,prefix_plane _ _ _ _ _ le_rfl]
  change (∑ j ∈ Finset.range n,g j)-b*n-d*(vertex p n).2.val=
    (∑ j ∈ Finset.range n,f j)-b*n-d*(vertex p n).2.val+u-f i
  linarith only [hg,hf]

/-- Resampling a weight upward on a maximizing path increases the true
endpoint score by at least that increment. Downward and unvisited
resampling still have nonnegative signed covariance product. -/
theorem endpoint_resample_cov_nonnegative {n : ℕ} (y : Fin (n+1)) (b d : ℝ)
    (ω : Site n → ℝᵒᵈ) (v : Site n) (u : ℝ) :
    0≤(endpointScore y (Function.update ω v (OrderDual.toDual u)) b d-endpointScore y ω b d)*
      (u-OrderDual.ofDual (ω v)) := by
  by_cases h : OrderDual.ofDual (ω v)≤u
  · apply mul_nonneg _ (sub_nonneg.mpr h)
    apply sub_nonneg.mpr
    apply endpointScore_mono_real
    intro w
    by_cases hw : w=v
    · subst w;simpa using h
    · simp [Function.update_of_ne hw]
  · have h' : u≤OrderDual.ofDual (ω v) := le_of_lt (lt_of_not_ge h)
    apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr h')
    apply sub_nonpos.mpr
    apply endpointScore_mono_real
    intro w
    by_cases hw : w=v
    · subst w;simpa using h'
    · simp [Function.update_of_ne hw]

theorem visited_resample_cov_lower {n : ℕ} (y : Fin (n+1)) (b d : ℝ)
    (ω : Site n → ℝᵒᵈ) (p : Path n y) (hp : endpointScore y ω b d=prefixScore ω b d p n)
    (i : ℕ) (hi : i<n) (u : ℝ) :
    let v := vertex p (i+1)
    (max 0 (u-OrderDual.ofDual (ω v)))^2≤
      (endpointScore y (Function.update ω v (OrderDual.toDual u)) b d-endpointScore y ω b d)*
        (u-OrderDual.ofDual (ω v)) := by
  dsimp only
  let v := vertex p (i+1)
  by_cases h : OrderDual.ofDual (ω v)≤u
  · have hpath := path_resample_exact p ω b d u i hi
    have hb := (endpointScore_le_iff y (Function.update ω v (OrderDual.toDual u)) b d _).mp le_rfl p
    rw [hpath,←hp] at hb
    have hh := mul_le_mul_of_nonneg_right (show u-OrderDual.ofDual (ω v)≤
      endpointScore y (Function.update ω v (OrderDual.toDual u)) b d-endpointScore y ω b d by linarith only [hb])
      (sub_nonneg.mpr h)
    rw [max_eq_right (sub_nonneg.mpr h),pow_two]
    exact hh
  · rw [max_eq_left (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))]
    simpa using endpoint_resample_cov_nonnegative y b d ω v u

#print axioms visited_resample_cov_lower
end KpzJumpAudit.FiniteLPP
