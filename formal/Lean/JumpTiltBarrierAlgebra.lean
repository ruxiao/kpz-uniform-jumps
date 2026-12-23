import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace KpzJumpAudit

/-- Ordered increments imply uniform control of every intermediate
tilt by the two endpoint fluctuations centered at the reference tilt.
The two inequalities are reversed for a site left of the anchor. -/
theorem ordered_tilt_center_bound (d lo hi x ylo yhi yr : ℝ) (ε : ℝ)
    (hε : 0≤ε) (hl : |lo-d|≤ε) (hh : |hi-d|≤ε)
    (horder : min ylo yhi≤yr ∧ yr≤max ylo yhi) :
    |yr-d*x|≤ε*|x|+max |ylo-lo*x| |yhi-hi*x| := by
  have h₁ : |ylo-d*x|≤ε*|x|+|ylo-lo*x| := by
    calc
      _=|(ylo-lo*x)+(lo-d)*x| := by congr 1;ring
      _≤|ylo-lo*x|+|(lo-d)*x| := abs_add_le _ _
      _≤_ := by rw [abs_mul];linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg x)]
  have h₂ : |yhi-d*x|≤ε*|x|+|yhi-hi*x| := by
    calc
      _=|(yhi-hi*x)+(hi-d)*x| := by congr 1;ring
      _≤|yhi-hi*x|+|(hi-d)*x| := abs_add_le _ _
      _≤_ := by rw [abs_mul];linarith [mul_le_mul_of_nonneg_right hh (abs_nonneg x)]
  have h₁' := abs_le.mp (h₁.trans (add_le_add_right (le_max_left |ylo-lo*x| |yhi-hi*x|) (ε*|x|)))
  have h₂' := abs_le.mp (h₂.trans (add_le_add_right (le_max_right |ylo-lo*x| |yhi-hi*x|) (ε*|x|)))
  apply abs_le.mpr
  constructor
  · have H : -(ε*|x|+max |ylo-lo*x| |yhi-hi*x|)+d*x≤min ylo yhi :=
      le_min (by linarith [h₁'.1]) (by linarith [h₂'.1])
    linarith [horder.1]
  · have H : max ylo yhi≤ε*|x|+max |ylo-lo*x| |yhi-hi*x|+d*x :=
      max_le (by linarith [h₁'.2]) (by linarith [h₂'.2])
    linarith [horder.2]

/-- Translate the endpoint barrier at common d into a deterministic
linear-diameter penalty for every candidate of every intermediate
tilt. The scale factor A/W is kept explicit. -/
theorem tilt_penalty_barrier (A W κ α ε z C S Y R X : ℝ)
    (hA : 0<A) (hW : 0<W) (hκ : 0<κ) (hα : 0≤α) (hε : 0≤ε)
    (hz : 1≤z) (hC : 0≤C) (hR : 0≤R) (hX : 0≤X)
    (hsmall : α+ε≤κ/2)
    (hS : S≤C*z*A-κ*A/W*R)
    (hY : |Y|≤C*z*A+(α+ε)*A/W*X)
    (hX' : X≤R+2*W) :
    S+Y≤(2*C+κ)*z*A-(κ/2)*A/W*R := by
  have h₁ := (abs_le.mp hY).2
  have h₂ := mul_le_mul_of_nonneg_left hX' (show 0≤(α+ε)*A/W by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hsmall (show 0≤A/W*(R+2*W) by positivity)
  have h₄ : (α+ε)*A/W*X≤(κ/2)*A/W*(R+2*W) := by
    apply h₂.trans
    convert h₃ using 1 <;> ring
  have h₅ : (κ/2)*A/W*(R+2*W)=(κ/2)*A/W*R+κ*A := by
    field_simp <;> ring
  have h₆ : κ*A≤κ*z*A := by nlinarith only [mul_nonneg (show 0≤κ*A by positivity) (show 0≤z-1 by linarith)]
  have hY' : Y≤C*z*A+((κ/2)*A/W*R+κ*A) := h₁.trans (add_le_add_right (h₄.trans_eq h₅) (C*z*A))
  calc
    _≤(C*z*A-κ*A/W*R)+(C*z*A+((κ/2)*A/W*R+κ*A)) := add_le_add hS hY'
    _=2*C*z*A-(κ/2)*A/W*R+κ*A := by ring
    _≤2*C*z*A-(κ/2)*A/W*R+κ*z*A := add_le_add_right h₆ _
    _=_ := by ring

/-- Comparing the upper penalty against just one good competitor
confines the actual tilted winner and bounds its un-tilted score
from below. -/
theorem tilted_winner_confinement (A W κ α ε z C B S Y R X : ℝ)
    (hA : 0<A) (hW : 0<W) (hκ : 0<κ) (hα : 0≤α) (hε : 0≤ε)
    (hz : 1≤z) (hC : 0≤C) (hB : 0≤B) (hR : 0≤R)
    (hsmall : α+ε≤κ/2)
    (hupper : S+Y≤(2*C+κ)*z*A-(κ/2)*A/W*R)
    (hcomp : -B*z*A≤S+Y)
    (hY : |Y|≤C*z*A+(α+ε)*A/W*X)
    (hX : X≤R+2*W) :
    let D := 2*(2*C+κ+B)/κ
    R≤D*z*W ∧ S≥-(B+C+(α+ε)*(D+2))*z*A := by
  let D := 2*(2*C+κ+B)/κ
  have hD : 0≤D := by unfold D;positivity
  have hR' : R≤D*z*W := by
    have H : (κ/2)*A/W*R≤(2*C+κ+B)*z*A := by linarith
    -- Avoid rearranging through an unproved sign: divide both sides directly.
    have H' : R≤((2*C+κ+B)*z*A)/((κ/2)*A/W) :=
      (le_div_iff₀ (by positivity : 0<(κ/2)*A/W)).2 (by simpa [mul_comm] using H)
    convert H' using 1 <;> unfold D <;> field_simp <;> ring
  refine ⟨hR',?_⟩
  have hX' : X≤(D+2)*z*W := by
    have H : 2*W≤2*z*W := by nlinarith only [mul_nonneg (show 0≤2*W by positivity) (show 0≤z-1 by linarith)]
    nlinarith only [hX,hR',H]
  have h₁ := mul_le_mul_of_nonneg_left hX' (show 0≤(α+ε)*A/W by positivity)
  have h₂ : (α+ε)*A/W*((D+2)*z*W)=(α+ε)*(D+2)*z*A := by field_simp <;> ring
  rw [h₂] at h₁
  linarith [(abs_le.mp hY).2]

#print axioms ordered_tilt_center_bound
#print axioms tilt_penalty_barrier
#print axioms tilted_winner_confinement
end KpzJumpAudit
