module

public import LPP.LowerTail.MarkInterval
public import LPP.LowerTail.MarkTerminalVisit
public import LPP.LowerTail.PathMass
public import LPP.LowerTail.Visit
import Mathlib.Tactic.Linarith

/-! # Anti-concentration for a free maximum with restricted terminals, p. 40 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP

namespace LowerTail

open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q c : ℝ} {m : ℤ}

def hitWindow (p q : ℝ) (hm : 0 < m) (E : Finset ℤ) (a b : ℝ) : Set (Site → ℝ) :=
  {ω | freeScore p q hm ω ∈ Ioo a b ∧ (freeTerminal p q hm ω : ℤ) ∈ E}

theorem measurableSet_hitWindow (p q : ℝ) (hm : 0 < m) (E : Finset ℤ) (a b : ℝ) :
    MeasurableSet (hitWindow p q hm E a b) := by
  have ht : Measurable (fun ω => (freeTerminal p q hm ω : ℤ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℤ))).comp (measurable_freeTerminal ..)
  exact ((measurable_freeScore _ _ _) measurableSet_Ioo).inter (ht E.measurableSet)

def totalReward (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (E : Finset ℤ)
    (a b : ℝ) (ω : Site → ℝ) :=
  ∑ z ∈ markSites m, visitReward hμ p q hm E z a b ω

theorem totalReward_integrable (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (E : Finset ℤ)
    (a b : ℝ) : Integrable (totalReward hμ p q hm E a b) (iid μ) :=
  integrable_finsetSum _ fun _ _ => integrable_visitReward hμ p q hm E _ a b

theorem totalReward_identity (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hm : 0 < m) (E : Finset ℤ) (a b : ℝ) :
    (∫ ω, totalReward hμ p (price μ p) hm E a b ω ∂iid μ) =
    ∫ ω, steinClip a b (freeScore p (price μ p) hm ω) *
      markSum μ p (price μ p) m E ω ∂iid μ := by
  simp only [totalReward,markSum,Finset.mul_sum]
  rw [integral_finsetSum _ fun z _ => integrable_visitReward hμ p (price μ p) hm E z a b,
    integral_finsetSum _ fun z _ => integrable_steinClip_marked hμ p (price μ p) hm E z a b]
  exact Finset.sum_congr rfl fun z _ => (integral_steinClip_marked hμ hp hm E z a b).symm

/-- The probability estimate on page 40, before division by the mass
threshold. Both constants work simultaneously for all labels above the mean. -/
theorem window_bound (hμ : ConditionB μ) :
    ∃ c₀ c : ℝ, 0 < c₀ ∧ 0 < c ∧
      ∀ p : ℝ, (∫ t,t ∂μ) < p → ∀ {m : ℤ} (hm : 0 < m) (E : Finset ℤ) {a b : ℝ}, a ≤ b →
        c₀ * (m:ℝ) * ((iid μ).real (hitWindow p (price μ p) hm E a b) - Real.exp (-c*m)) ≤
          (b-a) * Real.sqrt (m * (E.card:ℝ)) := by
  obtain ⟨d,c,hd,hc,hbad⟩ := exists_pathMass hμ
  refine ⟨d,c,hd,hc,?_⟩
  intro p hp m hm E a b hab
  let A := hitWindow p (price μ p) hm E a b
  let B := pathMassBad hμ m d
  have hm' : MeasurableSet (A \ B) :=
    (measurableSet_hitWindow ..).diff (measurableSet_pathMassBad hμ m d)
  have he : (iid μ).real A - Real.exp (-c*m) ≤ (iid μ).real (A \ B) := by
    apply sub_le_iff_le_add.mpr
    exact (measureReal_mono (show A ⊆ (A \ B) ∪ B from fun x hx =>
      by by_cases h : x ∈ B; exact Or.inr h; exact Or.inl ⟨hx,h⟩)).trans
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (hbad m hm)))
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ d*(m:ℝ))).trans ?_
  refine le_trans ?_ (clipped_markSum_le hμ p (price μ p) hm E hab)
  rw [← totalReward_identity hμ hp hm E a b]
  have hl := (integrable_const (μ := iid μ) (d*(m:ℝ))).indicator hm'
  have hr := totalReward_integrable hμ p (price μ p) hm E a b
  have hs : (A \ B).indicator (fun _ => d * (m:ℝ)) ≤ᵐ[iid μ]
      totalReward hμ p (price μ p) hm E a b := by
    filter_upwards [ae_visitReward_mass hμ hp hm] with ω hv
    by_cases hw : ω ∈ A \ B
    · rw [indicator_of_mem hw]
      exact hv E a b d hw.1.2 hw.1.1 hw.2
    · rw [indicator_of_notMem hw]
      exact Finset.sum_nonneg fun _ _ => visitReward_nonneg ..
  have hi := integral_mono_ae hl hr hs
  rw [integral_indicator_const _ hm', smul_eq_mul, mul_comm] at hi
  exact hi

end LowerTail

end LPP
