module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Function

/-!
# Space and height scales in Theorem 1.1

Here `D` is the variance rate and `lam` is minus the second derivative of
the shape section at the chosen direction. The identities on pp. 3 and 144
are conditional on their strict positivity. The symmetry argument on p. 171
uses only concavity and symmetry on the closed unit interval and differentiability
at its midpoint.
-/

@[expose] public section
noncomputable section

open Set

namespace LPP.Landscape

/-- Spatial constant in (1.2). -/
def beta (D lam : ℝ) : ℝ := (2 * D / lam ^ 2) ^ ((1 : ℝ) / 3)

/-- Height constant in (1.2). -/
def alpha (D lam : ℝ) : ℝ := (D ^ 2 / (2 * lam)) ^ ((1 : ℝ) / 3)

variable {D lam c : ℝ}

theorem beta_pos (hD : 0 < D) (hlam : 0 < lam) : 0 < beta D lam :=
  Real.rpow_pos_of_pos (by positivity) _

theorem alpha_pos (hD : 0 < D) (hlam : 0 < lam) : 0 < alpha D lam :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem cube_root_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx (n := 3) (by decide)

theorem beta_cube (hD : 0 < D) (hlam : 0 < lam) :
    beta D lam ^ 3 = 2 * D / lam ^ 2 :=
  cube_root_cube (by positivity)

theorem alpha_cube (hD : 0 < D) (hlam : 0 < lam) :
    alpha D lam ^ 3 = D ^ 2 / (2 * lam) :=
  cube_root_cube (by positivity)

/-- Proved. The curvature normalization at the start of §13. -/
theorem lam_mul_beta_sq (hD : 0 < D) (hlam : 0 < lam) :
    lam * beta D lam ^ 2 = 2 * alpha D lam := by
  apply (show Odd 3 from ⟨1, rfl⟩).pow_inj.mp
  rw [mul_pow, mul_pow, pow_right_comm (beta D lam), beta_cube hD hlam, alpha_cube hD hlam]
  field_simp

/-- Proved. The variance normalization at the start of §13. -/
theorem beta_mul_D (hD : 0 < D) (hlam : 0 < lam) :
    beta D lam * D = 2 * alpha D lam ^ 2 := by
  apply (show Odd 3 from ⟨1, rfl⟩).pow_inj.mp
  rw [mul_pow, mul_pow, pow_right_comm (alpha D lam), beta_cube hD hlam, alpha_cube hD hlam]
  field_simp

/-- Proved. A positive affine change of weights leaves the space scale unchanged. -/
theorem beta_scale (hD : 0 < D) (hlam : 0 < lam) (hc : 0 < c) :
    beta (c ^ 2 * D) (c * lam) = beta D lam := by
  apply (show Odd 3 from ⟨1, rfl⟩).pow_inj.mp
  rw [beta_cube (by positivity) (by positivity), beta_cube hD hlam]
  field_simp

/-- Proved. The height scale acquires the same factor as the weights. -/
theorem alpha_scale (hD : 0 < D) (hlam : 0 < lam) (hc : 0 < c) :
    alpha (c ^ 2 * D) (c * lam) = c * alpha D lam := by
  apply (show Odd 3 from ⟨1, rfl⟩).pow_inj.mp
  rw [mul_pow c (alpha D lam), alpha_cube (by positivity) (by positivity), alpha_cube hD hlam]
  field_simp

/-- Proved. The additive shift cancels in the normalized grid value (1.2).
Here `m` is the duration, `x` the displacement and `L` the original score. -/
theorem normalized_score_affine (hD : 0 < D) (hlam : 0 < lam) (hc : 0 < c)
    (a L d b x m N : ℝ) :
    (c * L + a * m - c * d * x - (a + c * b) * m) /
        (alpha (c ^ 2 * D) (c * lam) * N ^ ((1 : ℝ) / 3)) =
      (L - d * x - b * m) / (alpha D lam * N ^ ((1 : ℝ) / 3)) := by
  rw [alpha_scale hD hlam hc, mul_assoc c (alpha D lam),
    show c * L + a * m - c * d * x - (a + c * b) * m = c * (L - d * x - b * m) by ring,
    mul_div_mul_left _ _ hc.ne']

/-- The intercept `b(d)` from p. 2. A supporting line attains the supremum. -/
def intercept (f : ℝ → ℝ) (d : ℝ) : ℝ := sSup ((fun u => f u - d * u) '' Icc 0 1)

variable {f : ℝ → ℝ}

/-- Proved. The slope of the transformed shape section on p. 3. -/
theorem deriv_affine (f : ℝ → ℝ) (a c v : ℝ) :
    deriv (fun u => a + c * f u) v = c * deriv f v := by
  rw [deriv_const_add, deriv_const_mul_field]

/-- Proved. The curvature parameter scales by the multiplicative factor. -/
theorem curvature_affine (f : ℝ → ℝ) (a c v : ℝ) :
    -deriv (deriv (fun u => a + c * f u)) v = c * (-deriv (deriv f) v) := by
  rw [deriv_const_add', deriv_const_mul_field', deriv_const_mul_field, mul_neg]

theorem intercept_eq_of_support {v d : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ f v + d * (u - v)) :
    intercept f d = f v - d * v := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨v, hv, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  linarith [hs u hu]

/-- Proved. The intercept transforms by the affine map on weights. -/
theorem intercept_affine (hf : ContinuousOn f (Icc 0 1)) (hc : 0 < c) (a d : ℝ) :
    intercept (fun u => a + c * f u) (c * d) = a + c * intercept f d := by
  have hcont : ContinuousOn (fun u => f u - d * u) (Icc 0 1) :=
    hf.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
  have hs : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ f v + d * (u - v) := by
    intro u hu
    have h := isMaxOn_iff.mp hmax u hu
    linarith
  have hs' : ∀ u ∈ Icc (0 : ℝ) 1, a + c * f u ≤ a + c * f v + c * d * (u - v) := by
    intro u hu
    linarith only [mul_le_mul_of_nonneg_left (hs u hu) hc.le]
  rw [intercept_eq_of_support hv hs, intercept_eq_of_support hv hs']
  ring

/-- Proved. A symmetric concave section takes its largest value on the diagonal. -/
theorem isMaxOn_half (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hsymm : ∀ u ∈ Icc (0 : ℝ) 1, f (1 - u) = f u) :
    IsMaxOn f (Icc 0 1) (1 / 2) := by
  refine isMaxOn_iff.mpr fun u hu => ?_
  have hv : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := hf.2 hu hv hhalf hhalf (by norm_num)
  simp only [smul_eq_mul, hsymm u hu] at h
  rw [show (1 : ℝ) / 2 * u + 1 / 2 * (1 - u) = 1 / 2 by ring] at h
  linarith

theorem deriv_half_eq_zero (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hsymm : ∀ u ∈ Icc (0 : ℝ) 1, f (1 - u) = f u)
    (hdiff : DifferentiableAt ℝ f (1 / 2)) : deriv f (1 / 2) = 0 :=
  ((isMaxOn_half hf hsymm).isLocalMax (Icc_mem_nhds (by norm_num) (by norm_num))).hasDerivAt_eq_zero
    hdiff.hasDerivAt

theorem intercept_zero (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hsymm : ∀ u ∈ Icc (0 : ℝ) 1, f (1 - u) = f u) :
    intercept f 0 = f (1 / 2) := by
  have hs := isMaxOn_iff.mp (isMaxOn_half hf hsymm)
  simpa using intercept_eq_of_support (f := f) (v := 1 / 2) (d := 0)
    (by constructor <;> norm_num) (by simpa using hs)

end LPP.Landscape
