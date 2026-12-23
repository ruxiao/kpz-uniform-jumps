import JumpUniformResample
import JumpFreeResample

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem free_abs_bound (n : ℕ) (ω : Site n → ℝᵒᵈ) (b d : ℝ)
    (hω : ∀ z,0≤OrderDual.ofDual (ω z) ∧ OrderDual.ofDual (ω z)≤1) :
    |freeScore n ω b d|≤(n:ℝ)*(1+|b|+|d|) := by
  obtain ⟨y,hy⟩ := freeScore_attained n ω b d
  rw [hy]
  exact endpoint_abs_bound y ω b d hω

theorem updatedFree_measurable (n : ℕ) (b d : ℝ)
    (ω : Site n → ℝᵒᵈ) (v : Site n) :
    Measurable (fun u : ℝ => freeScore n (Function.update ω v (OrderDual.toDual u)) b d) := by
  classical
  apply (freeScore_measurable n b d).comp
  apply Measurable.of_eval
  intro z
  by_cases h : z=v
  · subst z
    simp only [Function.update_self]
    exact measurable_id
  · simpa only [Function.update_of_ne h] using (measurable_const : Measurable (fun _ : ℝ => ω z))

theorem uniform_free_visited_resampling_integral {n : ℕ} (y : Fin (n+1)) (b d : ℝ)
    (ω : Site n → ℝᵒᵈ) (hω : ∀ z,0≤OrderDual.ofDual (ω z) ∧ OrderDual.ofDual (ω z)≤1)
    (p : Path n y) (hp : freeScore n ω b d=prefixScore ω b d p n)
    (i : ℕ) (hi : i<n) :
    let v := vertex p (i+1)
    let w := OrderDual.ofDual (ω v)
    (1-w)^3/8≤
      ∫ u,(freeScore n (Function.update ω v (OrderDual.toDual u)) b d-freeScore n ω b d)*
        (u-w) ∂LPP.uniformWeights := by
  classical
  dsimp only
  let v := vertex p (i+1)
  let w := OrderDual.ofDual (ω v)
  let F (u : ℝ) := freeScore n (Function.update ω v (OrderDual.toDual u)) b d
  let q := freeScore n ω b d
  let G (u : ℝ) := (F u-q)*(u-w)
  let H (u : ℝ) := (max 0 (u-w))^2
  have hw : w∈Icc (0:ℝ) 1 := hω v
  have hμ : ∀ᵐ u ∂LPP.uniformWeights,u∈Icc (0:ℝ) 1 := by
    rw [←LPP.uniform_support];exact Measure.support_mem_ae
  let M := (n:ℝ)*(1+|b|+|d|)
  have hiG : Integrable G LPP.uniformWeights := by
    refine Integrable.of_bound (((updatedFree_measurable n b d ω v).sub_const q).mul
      (measurable_id.sub_const w)).aestronglyMeasurable (2*M) ?_
    filter_upwards [hμ] with u hu
    have hupdate (z : Site n) : 0≤OrderDual.ofDual (Function.update ω v (OrderDual.toDual u) z) ∧
      OrderDual.ofDual (Function.update ω v (OrderDual.toDual u) z)≤1 := by
      by_cases hz : z=v
      · subst z
        simp only [Function.update_self]
        exact hu
      · simp only [Function.update_of_ne hz];exact hω z
    have hb : |F u|≤M := free_abs_bound n _ b d hupdate
    have hq : |q|≤M := free_abs_bound n ω b d hω
    have hab : |u-w|≤1 := abs_le.mpr ⟨by linarith [hu.1,hw.2],by linarith [hu.2,hw.1]⟩
    change ‖(F u-q)*(u-w)‖≤2*M
    rw [Real.norm_eq_abs,abs_mul]
    have h1 := (abs_sub (F u) q).trans (add_le_add hb hq)
    have h2 := mul_le_mul h1 hab (abs_nonneg _) (by unfold M;positivity : 0≤M+M)
    linarith only [h2]
  have hiH : Integrable H LPP.uniformWeights := by
    refine Integrable.of_bound ((measurable_const.max (measurable_id.sub measurable_const)).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hμ] with u hu
    have h : 0≤max 0 (u-w) ∧ max 0 (u-w)≤1 := ⟨le_max_left ..,max_le (by norm_num) (by linarith [hu.2,hw.1])⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [h.1,h.2,mul_nonneg h.1 (show 0≤1-max 0 (u-w) by linarith)]
  have h := integral_mono hiH hiG (free_visited_resample_cov_lower b d ω p hp i hi)
  exact (uniform_increase_cube w hw).trans h

#print axioms uniform_free_visited_resampling_integral
end KpzJumpAudit.FiniteLPP
