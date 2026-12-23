module

public import LPP.Profile.Moment
public import LPP.Profile.TwoSiteIntegral

/-!
# The stationary profile for an interior direction

Choose the label corresponding to the derivative at v. This connects
the identity on reversed antidiagonals to the variance in Theorem 1.1.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace LPP.Profile
open Stationary Directional Shape Landscape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}

/-- All components come from the same law. -/
structure Realization (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) where
  p : ℝ
  C : ℝ
  ν : ProbabilityMeasure State
  B : BusemannField
  interior : v ∈ Ioo (0:ℝ) 1
  label_gt : (∫ t, t ∂μ) < p
  slope_eq : Shape.slope μ p = deriv (simplex μ) v
  constant_pos : 0 < C
  law : RecoveringLaw (iidLaw μ) ν
  integrable : ∀ x, Integrable (fromZero x) (ν : Measure State)
  mean : ∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
      p * (y-x).1 + price μ p * (y-x).2
  limit : DirectionalLimit ν v
  represents : Represents μ p ν B
  busemann : BusemannLimit μ v B
  maximal : MaxBound μ p ν C

theorem realization_exists (hμ : ConditionB μ) (hv : v ∈ Ioo (0:ℝ) 1) :
    Nonempty (Realization μ v) := by
  let d := deriv (simplex μ) v
  have hp := mean_lt_label hμ d
  obtain ⟨C,hC,h⟩ := directional_field hμ hp le_rfl
  obtain ⟨ν,B,hν,_,hi,he,_,hl,hr,hm⟩ := h _ (left_mem_Icc.mpr le_rfl)
  have hc : v ∈ simplexContacts μ (Shape.slope μ (label μ d)) := by
    rw [slope_label hμ]
    exact deriv_contact hμ hv ((simplex_regular hμ).1 v hv)
  exact ⟨⟨label μ d,C,ν,B,hv,hp,slope_label hμ d,hC,hν,hi,he,
    hl.mono fun _ h' => h' v hc,hr,hr.limit hc,hm⟩⟩

namespace Realization

variable (r : Realization μ v)

theorem independent (t : ℤ) : IndepFun (pinned t) (future t) (r.ν : Measure State) :=
  indep_pinned_future r.law r.interior r.limit t

theorem invariant :
    MeasurePreserving (fun a : Row × Row => pin (update a.2 a.1))
      ((pinnedLaw r.ν).prod (rowLaw μ)) (pinnedLaw r.ν) :=
  update_preserving r.law r.interior r.limit

theorem mean_step (i : ℤ) :
    (∫ s, J i s ∂(r.ν : Measure State)) = deriv (simplex μ) v :=
  (integral_J r.mean i).trans r.slope_eq

theorem square_integrable (x y : Site) : MemLp (fun ω => r.B ω x y) 2 (iid μ) :=
  memLp_B_two r.maximal r.law r.represents x y

theorem variance_eq (m : ℕ) :
    horizontalVariance μ r.B m = V r.ν (deriv (simplex μ) v) m := by
  rw [← r.slope_eq, horizontalVariance_eq_V r.law r.represents r.maximal]

theorem variance_le (m : ℕ) :
    horizontalVariance μ r.B m ≤ 4 * r.C ^ 2 * m :=
  horizontalVariance_le r.law r.represents r.maximal m

end Realization

/-- In particular the original variance has a linear upper bound, before
identifying the asymptotic rate. -/
theorem busemann_moment_bound (hμ : ConditionB μ) (hv : v ∈ Ioo (0:ℝ) 1) :
    ∃ (B : BusemannField) (C : ℝ), 0 < C ∧ Measurable B ∧ BusemannLimit μ v B ∧
      (∀ x y, MemLp (fun ω => B ω x y) 2 (iid μ)) ∧
      ∀ m : ℕ, horizontalVariance μ B m ≤ C * m := by
  obtain ⟨r⟩ := realization_exists hμ hv
  have := r.constant_pos
  exact ⟨r.B,4*r.C^2,by positivity,r.represents.1,r.busemann,r.square_integrable,r.variance_le⟩

end LPP.Profile
