import JumpUniformFourthMoment
import JumpUniformVariancePositive
import JumpMomentInterpolation

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
open scoped ENNReal
namespace KpzJumpAudit

/-- The positive part of the true centered Uniform Busemann diagonal
increment is at least order sqrt(k), uniformly on every compact label interval. -/
theorem uniform_diagonal_positive_part_compact {p₀ p₁ : ℝ}
    (hp₀ : (∫ t,t ∂uniformWeights)<p₀) (hp₁ : p₀≤p₁) :
    ∃ a : ℝ, 0<a ∧ ∀ v ∈ Ioo (0:ℝ) 1,
      let p := label uniformWeights (deriv (simplex uniformWeights) v)
      let q := price uniformWeights p
      p∈Icc p₀ p₁ →
      ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      ∀ k : ℕ, 2≤k →
        a*Real.sqrt k ≤ ∫ ω,max 0 (B ω 0 (k,-(k:ℤ))-(p-q)*k) ∂iid uniformWeights := by
  obtain ⟨c,hc,Hlow⟩ := uniform_diagonal_variance_lower
  obtain ⟨C,hC,Hhigh⟩ := uniform_diagonal_fourth_compact hp₀ hp₁
  obtain ⟨a,ha,H⟩ := moment_interpolation_positive (P:=iid uniformWeights) (c/2) C (by positivity) hC
  refine ⟨a,ha,?_⟩
  intro v hv
  dsimp only
  let p := label uniformWeights (deriv (simplex uniformWeights) v)
  let q := price uniformWeights p
  change p ∈ Icc p₀ p₁ → _
  intro hp
  obtain ⟨B,hM,hB,HB⟩ := Hlow v hv
  refine ⟨B,hM,hB,?_⟩
  intro k hk
  let y : Site := (k,-(k:ℤ))
  let X := fun ω => B ω 0 y - (p-q)*k
  have h := uniform_Busemann_L2_mean v hv B hM hB 0 y
  change MemLp (fun ω=>B ω 0 y) 2 (iid uniformWeights) ∧
    (∫ ω,B ω 0 y ∂iid uniformWeights)=p*(y-0).1+q*(y-0).2 at h
  have he : (∫ ω,B ω 0 y ∂iid uniformWeights)=(p-q)*k := by
    rw [h.2]
    simp [y]
    ring
  have hX : MemLp X 2 (iid uniformWeights) := h.1.sub (memLp_const _)
  have hXi : Integrable X (iid uniformWeights) := hX.integrable (by norm_num)
  have hXm : (∫ ω,X ω ∂iid uniformWeights)=0 := by
    unfold X
    rw [integral_sub (h.1.integrable (by norm_num)) (integrable_const _),he]
    simp
  have h4 := Hhigh v hv hp B hM hB k
  change Integrable (fun ω=>X ω^4) (iid uniformWeights) ∧ (∫ ω,X ω^4 ∂iid uniformWeights)≤C*(k:ℝ)^2 at h4
  have hl := HB k (by omega)
  unfold horizontalVariance at hl
  change c*((k:ℝ)-1)≤variance (fun ω=>B ω 0 y) (iid uniformWeights) at hl
  rw [variance_eq_integral h.1.aemeasurable,he] at hl
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have he' : (c/2)*(k:ℝ)≤c*((k:ℝ)-1) := by nlinarith only [mul_le_mul_of_nonneg_left hk' hc.le]
  have hX2 : (c/2)*(k:ℝ)≤∫ ω,X ω^2 ∂iid uniformWeights := he'.trans hl
  exact H (k:ℝ) X (by linarith) hXi hX.integrable_sq h4.1 hXm hX2 h4.2

#print axioms uniform_diagonal_positive_part_compact
end KpzJumpAudit
