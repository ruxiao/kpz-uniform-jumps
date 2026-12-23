import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace KpzJumpAudit

/-- The elementary contact/tangent inequalities in §17.2. The sign
of the tilt matters: f = ψ_d, g = ψ_e, and the contact z is between
a d-contact and the near-contact x.  This lemma is the geometric
part only, not the probabilistic uniform-slope comparison. -/
theorem slope_contact_tangent_bound (f g : ℝ→ℝ) (δ s z x : ℝ)
    (hδ : 0<δ) (hxz : z≤x) (hf : ∀ y,0≤f y)
    (hx : f x≤2*s)
    (htz : ∀ y,f z+δ*(y-z)≤f y)
    (htx : ∀ y,f x+2*δ*(y-x)≤f y)
    (hg : ∀ y,g y=f y-f z-δ*(y-z)) :
    f z+δ*|x-z|≤2*s ∧ ∀ y, δ*|y-z|-6*s≤g y := by
  have h₁ := (htz x).trans hx
  have hprod : 0≤δ*(x-z) := mul_nonneg hδ.le (sub_nonneg.mpr hxz)
  have hfz : 0≤f z := hf z
  have hfx : 0≤f x := hf x
  have hz : f z≤2*s := by linarith
  have hwidth : δ*(x-z)≤2*s := by linarith
  have hs : 0≤s := by linarith
  refine ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hxz)];exact h₁,?_⟩
  intro y
  rw [hg]
  rcases le_total y z with hy|hy
  · rw [abs_of_nonpos (sub_nonpos.mpr hy)]
    linarith only [hf y,hz,hs]
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    have H := htx y
    have he : 2*δ*(y-x)=2*δ*(y-z)-2*(δ*(x-z)) := by ring
    rw [he] at H
    linarith only [H,hwidth,hz,hfx]

/-- For any tilted level s', the lower affine growth controls the
diameter of the new sublevel interval. This is the geometric origin
of the inequality W'e ≤ O((A'+6A)/δ). -/
theorem slope_sublevel_diameter (g : ℝ→ℝ) (δ s s' z : ℝ) (hδ : 0<δ)
    (hg : ∀ y,δ*|y-z|-6*s≤g y) :
    ∀ y₁ y₂ : ℝ,g y₁≤s'→g y₂≤s'→|y₁-y₂|≤2*(s'+6*s)/δ := by
  intro y₁ y₂ h₁ h₂
  have hA : δ*|y₁-z|≤s'+6*s := by have := hg y₁;linarith
  have hB : δ*|y₂-z|≤s'+6*s := by have := hg y₂;linarith
  have h := abs_add_le (y₁-z) (z-y₂)
  rw [show y₁-z+(z-y₂)=y₁-y₂ by ring,abs_sub_comm z y₂] at h
  apply (le_div_iff₀ hδ).2
  have H := mul_le_mul_of_nonneg_left h hδ.le
  rw [mul_add] at H
  linarith only [H,hA,hB]

#print axioms slope_contact_tangent_bound
#print axioms slope_sublevel_diameter
end KpzJumpAudit
