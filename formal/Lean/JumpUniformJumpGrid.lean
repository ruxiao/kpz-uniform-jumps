import JumpGridClosure
import JumpUniformIncrementSeparation
import JumpUniformDirectionalL2
import JumpActualTiltTranslate

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- Numerical input from §4.2 for one actual family on a compact interval.
Only finite deterministic grids and survival probabilities occur here. -/
def SummableBirthBound {a b C : ℝ} (f : ∀ d : Icc a b, UniformTilt C d) : Prop :=
  ∃ g : ℕ → ℝ, Summable g ∧ ∀ (n : ℕ) (z : ℕ → Icc a b), Monotone z → ∀ k : ℕ,
    (∑ j ∈ Finset.range n, (iid uniformWeights).real
      (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)) ≤ g k

def UniformBirthGridEstimate (a b : ℝ) : Prop :=
  ∃ (C : ℝ) (f : ∀ d : Icc a b, UniformTilt C d), SummableBirthBound f

theorem summableBirthBound_of_power {a b C : ℝ} (f : ∀ d : Icc a b, UniformTilt C d)
    (C₀ : ℝ) (h : ∀ (n : ℕ) (z : ℕ → Icc a b), Monotone z → ∀ k : ℕ,
      (∑ j ∈ Finset.range n, (iid uniformWeights).real
        (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)) ≤ C₀ * ((k:ℝ)+1)^(-(5:ℝ)/4)) :
    SummableBirthBound f := by
  refine ⟨_, ?_, h⟩
  have hs : Summable (fun k : ℕ => (k:ℝ)^(-(5:ℝ)/4)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).mpr hs).mul_left C₀

/-- A choice at each slope. No regularity in the slope or common event of
directional convergence is required to make this choice. -/
structure UniformBusemannFamily where
  B : ℝ → BusemannField
  measurable : ∀ d, Measurable (B d)
  limit : ∀ d, BusemannLimit uniformWeights (uniformContact d) (B d)

theorem uniformBusemannFamily_nonempty : Nonempty UniformBusemannFamily := by
  have H : ∀ d, ∃ B : BusemannField, Measurable B ∧
      BusemannLimit uniformWeights (uniformContact d) B := by
    intro d
    obtain ⟨_, _, h⟩ := uniform_stationary_profile_compact d d le_rfl
    obtain ⟨_, B, _, _, hr, hb, _⟩ := h d ⟨le_rfl, le_rfl⟩
    exact ⟨B, hr.1, hb⟩
  choose B hm hl using H
  exact ⟨⟨B, hm, hl⟩⟩

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

/-- Adjacent antidiagonal increment based at x. -/
def J (x : LPP.Site) (d : ℝ) (ω : Environment) : ℝ := F.B d ω x (x + (1, -1))

theorem J_measurable (x : LPP.Site) (d : ℝ) : Measurable (F.J x d) :=
  measurable_pi_iff.mp (measurable_pi_iff.mp (F.measurable d) x) _

theorem J_order (x : LPP.Site) (d e : ℝ) (hde : d ≤ e) :
    ∀ᵐ ω ∂iid uniformWeights, F.J x d ω ≤ F.J x e ω := by
  filter_upwards [actual_busemann_order (uniform_contact_interior e) (uniform_contact_interior d)
    (uniform_contact_antitone hde) (F.limit e) (F.limit d)] with ω ho
  exact ho _ _ (by simp [Northwest])

theorem J_mean (x : LPP.Site) (d : ℝ) :
    Integrable (F.J x d) (iid uniformWeights) ∧
      ∫ ω, F.J x d ω ∂iid uniformWeights = d := by
  have h := uniform_Busemann_L2_mean _ (uniform_contact_interior d) _ (F.measurable d)
    (F.limit d) x (x + (1, -1))
  have hd : deriv (simplex uniformWeights) (uniformContact d) = d :=
    uniformSlopeIso.apply_symm_apply (OrderDual.toDual d)
  refine ⟨h.1.integrable (by norm_num), ?_⟩
  unfold J
  rw [h.2, hd, add_sub_cancel_left]
  simpa [Shape.slope, sub_eq_add_neg] using slope_label uniform_conditionB d

/-- Translation covariance transfers comparisons to any site. -/
theorem J_compare {d : ℝ} {B : BusemannField}
    (hB : BusemannLimit uniformWeights (uniformContact d) B) (x : LPP.Site) :
    ∀ᵐ ω ∂iid uniformWeights,
      F.J x d ω = B (translate x ω) (-(site 0 0)) (-(site (-1) 0)) := by
  filter_upwards [actual_busemann_translate (uniform_contact_interior d) hB x,
    (F.limit d).unique hB (uniform_contact_interior d)] with ω ht he
  unfold J
  rw [ht, he, show -(site 0 0) = 0 by ext <;> simp [site],
    show -(site (-1) 0) = (1,-1) by ext <;> simp [site], zero_add, add_comm x]

theorem J_separation {d e : ℝ} {B D : BusemannField} (hde : d ≤ e)
    (hMB : Measurable B) (hMD : Measurable D)
    (hB : BusemannLimit uniformWeights (uniformContact d) B)
    (hD : BusemannLimit uniformWeights (uniformContact e) D) (x : LPP.Site) :
    (iid uniformWeights).real {ω | F.J x d ω ≠ F.J x e ω} =
      ∑' k, (iid uniformWeights).real (actualBirthSurvival B D k) := by
  let A := {ω | B ω (-(site 0 0)) (-(site (-1) 0)) ≠ D ω (-(site 0 0)) (-(site (-1) 0))}
  have hm : MeasurableSet A := (measurableSet_eq_fun
    (measurable_pi_iff.mp (measurable_pi_iff.mp hMB _) _)
    (measurable_pi_iff.mp (measurable_pi_iff.mp hMD _) _)).compl
  have ha : {ω | F.J x d ω ≠ F.J x e ω} =ᵐ[iid uniformWeights] translate x ⁻¹' A := by
    filter_upwards [F.J_compare hB x, F.J_compare hD x] with ω hb hd
    simp [A, hb, hd]
  rw [measureReal_congr ha, (iid_translate uniformWeights x).measureReal_preimage hm.nullMeasurableSet]
  exact (uniform_increment_separation d e hde B D hB hD).2

/-- Uniform bound on expected numbers of adjacent changes, obtained by
summing the survival rates in time. -/
theorem J_grid_bound {a b : ℝ} (h : UniformBirthGridEstimate a b) :
    ∃ D : ℝ, ∀ (x : LPP.Site) (n : ℕ) (z : ℕ → Icc a b), Monotone z →
      ∑ j ∈ Finset.range n, (iid uniformWeights).real
        {ω | F.J x (z j) ω ≠ F.J x (z (j+1)) ω} ≤ D := by
  obtain ⟨C, f, g, hg, hfg⟩ := h
  refine ⟨∑' k, g k, ?_⟩
  intro x n z hz
  let b₀ := fun j k => (iid uniformWeights).real
    (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)
  have hs : ∀ j ∈ Finset.range n, Summable (b₀ j) := fun j _ =>
    (uniform_increment_separation _ _ (hz (Nat.le_succ j)) _ _
      (f (z j)).buse (f (z (j+1))).buse).1
  calc
    _ = ∑ j ∈ Finset.range n, ∑' k, b₀ j k := by
      exact Finset.sum_congr rfl fun j _ => F.J_separation (hz (Nat.le_succ j))
        (f (z j)).rep.1 (f (z (j+1))).rep.1 (f (z j)).buse (f (z (j+1))).buse x
    _ = ∑' k, ∑ j ∈ Finset.range n, b₀ j k := (Summable.tsum_finsetSum hs).symm
    _ ≤ _ := (summable_sum hs).tsum_le_tsum (hfg n z hz) hg

theorem J_countable_grid {a b : ℝ} (h : UniformBirthGridEstimate a b) (x : LPP.Site)
    (z : ℕ → Icc a b) :
    ∀ᵐ ω ∂iid uniformWeights, (Set.range fun j => F.J x (z j) ω).Finite := by
  obtain ⟨D, hD⟩ := F.J_grid_bound h
  exact countable_grid_finite_range (iid uniformWeights) (fun i : Icc a b => F.J x i)
    (fun i => F.J_measurable x i) (fun i j hij => F.J_order x i j hij) D (hD x) z

#print axioms J_mean
#print axioms J_countable_grid
#print axioms summableBirthBound_of_power
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
