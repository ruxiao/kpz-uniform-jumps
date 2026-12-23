module

public import LPP.Directional.SeparatedOptima
public import LPP.Disjoint.PathsComparison

/-!
# A disjoint occurrence bound for free maxima, p. 49

For different terminal columns the maximizing paths give disjoint
witnesses to the two exceedances. Lemma 3.4 reduces their joint probability
to a product. The only extra term is the probability of a common terminal.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open LowerTail Shape LPP.Disjoint

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ} {hm : 0 < m}

private def freeTest (p q : ℝ) (m i : ℤ) (t : ℝ)
    (a : Σ y : ℤ, Path (i,0) (y,m-1)) : RowTest :=
  ⟨(i,0),(a.fst,m-1),a.snd,p,q,t⟩

private def freeTests (p q : ℝ) (m i : ℤ) (t : ℝ) : PathFamily :=
  PathFamily.rows (freeTest p q m i t)

theorem shiftedScore_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) (hm : 0 < m) (i : ℤ) (t : ℝ) :
    (iid μ).real {ω | t < shiftedScore p q hm i ω} =
      (iid μ).real {ω | t < freeScore p q hm ω} :=
  (iid_translate μ (i,0)).measureReal_preimage
    (measurableSet_lt measurable_const (measurable_freeScore p q hm)).nullMeasurableSet

private theorem freeTests_law (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (i : ℤ) (t : ℝ) :
    (iid μ).real (freeTests p (price μ p) m i t).event =
      (iid μ).real {ω | t < freeScore p (price μ p) hm ω} := by
  rw [← shiftedScore_law μ p (price μ p) hm i t]
  apply measureReal_congr
  filter_upwards [ae_freeOptima hμ hp hm] with ω hω
  rw [freeTests, PathFamily.mem_rows]
  constructor
  · rintro ⟨⟨y,a⟩,ha⟩
    exact lt_of_lt_of_le ha (hω.dominates i y a)
  · intro h
    obtain ⟨a,ha⟩ := hω.attained i
    exact ⟨⟨_,a⟩,lt_of_lt_of_eq h ha.symm⟩

private theorem FreeOptima.disjoint_or_equal {ω : Site → ℝ} (h : FreeOptima p q hm ω)
    (i k : ℤ) (t : ℝ) (hi : t < shiftedScore p q hm i ω) (hk : t < shiftedScore p q hm k ω) :
    ω ∈ ((freeTests p q m i t).pair (freeTests p q m k t)).event ∨
      shiftedTerminal p q hm i ω = shiftedTerminal p q hm k ω := by
  by_cases he : shiftedTerminal p q hm i ω = shiftedTerminal p q hm k ω
  · exact Or.inr he
  obtain ⟨a,ha⟩ := h.attained i
  obtain ⟨b,hb⟩ := h.attained k
  left
  unfold freeTests
  rw [PathFamily.mem_pair_rows]
  exact ⟨⟨_,a⟩,⟨_,b⟩, (fun _ hva hvb => he (h.eq_of_meet ha hb hva hvb)),
    hi.trans_eq ha.symm, hk.trans_eq hb.symm⟩

theorem shiftedScore_pair_le (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (i k : ℤ) (t : ℝ) :
    (iid μ).real {ω | t < shiftedScore p (price μ p) hm i ω ∧
      t < shiftedScore p (price μ p) hm k ω} ≤
      ((iid μ).real {ω | t < freeScore p (price μ p) hm ω})^2 +
      (iid μ).real {ω | shiftedTerminal p (price μ p) hm i ω =
        shiftedTerminal p (price μ p) hm k ω} := by
  have h := PathFamily.pair_le μ (freeTests p (price μ p) m i t)
    (freeTests p (price μ p) m k t)
  rw [freeTests_law hμ hp hm, freeTests_law hμ hp hm, ← pow_two] at h
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add h le_rfl))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_freeOptima hμ hp hm] with ω hω
  intro he
  exact hω.disjoint_or_equal i k t he.1 he.2

end LPP.Directional
