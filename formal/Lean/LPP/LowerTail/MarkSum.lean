module

public import LPP.LowerTail.Orthogonal
import Mathlib.Tactic.Linarith

/-! # Second moment of the sum of marks, p. 40 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ}
  {ω : Site → ℝ} {v z : Site} {E : Finset ℤ}

def markSites (m : ℤ) : Finset Site :=
  (Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) m).image fun t => (t.2-t.1,t.1)

theorem mem_markSites : z ∈ markSites m ↔ 0 ≤ z.2 ∧ z.2 < m ∧ 0 ≤ layer z ∧ layer z < m := by
  rw [markSites, Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,ht,rfl⟩
    simpa [layer, and_assoc] using ht
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨(z.2,layer z), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨ha,hb⟩,Finset.mem_Ico.mpr ⟨hc,hd⟩⟩, by simp [layer]⟩

def markSum (μ : Measure ℝ) [IsProbabilityMeasure μ] (p q : ℝ) (m : ℤ) (E : Finset ℤ)
    (ω : Site → ℝ) := ∑ z ∈ markSites m, marked μ p q m E z ω

theorem integrable_markSum (hμ : ConditionB μ) (p q : ℝ) (m : ℤ) (E : Finset ℤ) :
    Integrable (markSum μ p q m E) (iid μ) :=
  integrable_finsetSum _ fun _ _ => integrable_marked hμ _ _ _ _ _

theorem markSum_mean (hμ : ConditionB μ) (p q : ℝ) (m : ℤ) (E : Finset ℤ) :
    (∫ ω, markSum μ p q m E ω ∂iid μ) = 0 := by
  unfold markSum
  rw [integral_finsetSum _ fun z _ => integrable_marked hμ p q m E z]
  simp [marked_mean hμ]

theorem integrable_mark (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) (m : ℤ) (E : Finset ℤ) (z : Site) :
    Integrable (mark p q m E z) (iid μ) := by
  refine Integrable.of_bound (measurable_mark p q m E z).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (mark_mem ..).1]
  exact (mark_mem ..).2

theorem markSum_square (hμ : ConditionB μ) (p q : ℝ) (m : ℤ) (E : Finset ℤ) :
    Integrable (fun ω => markSum μ p q m E ω ^ 2) (iid μ) ∧
    (∫ ω, markSum μ p q m E ω ^ 2 ∂iid μ) ≤
      ∑ z ∈ markSites m, ∫ ω, mark p q m E z ω ∂iid μ := by
  let X := marked μ p q m E
  have hi (v z : Site) : Integrable (fun ω => X v ω * X z ω) (iid μ) :=
    integrable_marked_mul hμ _ _ _ _ _ _
  have hs (v : Site) :
      Integrable (fun ω => ∑ z ∈ markSites m, X v ω * X z ω) (iid μ) :=
    integrable_finsetSum _ fun z _ => hi v z
  simp only [markSum, sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun v _ => hs v, ?_⟩
  rw [integral_finsetSum _ fun v _ => hs v]
  apply Finset.sum_le_sum
  intro v hv
  rw [integral_finsetSum _ fun z _ => hi v z, Finset.sum_eq_single_of_mem v hv]
  · apply integral_mono (hi v v) (integrable_mark μ p q m E v)
    intro ω
    change X v ω * X v ω ≤ mark p q m E v ω
    have h0 : |X v ω| ≤ mark p q m E v ω := abs_marked_le ..
    rw [← sq, ← sq_abs, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h0.trans (mark_mem ..).2)).trans h0
  · exact fun z _ hz => marked_orthogonal hμ p q m E hz.symm

private theorem count_shifts (S E : Finset ℤ) (r y : ℤ) :
    (∑ l ∈ S, if l-r+y ∈ E then (1:ℝ) else 0) ≤ E.card := by
  let D := S.filter (fun l => l-r+y ∈ E)
  have hh : D.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun l => l-r+y)
    · exact fun _ hl => (Finset.mem_filter.mp hl).2
    · intro l _ k _ h
      dsimp at h
      omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hh

theorem marks_per_row (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) {r : ℤ} (hr : r < m) (E S : Finset ℤ) :
    (∑ l ∈ S, ∫ ω, mark p q m E (l-r,r) ω ∂iid μ) ≤ E.card := by
  let Y (ω : Site → ℝ) := (freeTerminal p q (sub_pos.mpr hr) ω : ℤ)
  let X (l : ℤ) (ω : Site → ℝ) := if l-r+Y ω ∈ E then (1:ℝ) else 0
  have hY : Measurable Y :=
    (measurable_of_countable (fun n : ℕ => (n : ℤ))).comp (measurable_freeTerminal ..)
  have hi (l : ℤ) : Integrable (X l) (iid μ) := by
    have hX : Measurable (X l) :=
      (measurable_of_countable (fun k => if l-r+k ∈ E then (1:ℝ) else 0)).comp hY
    refine Integrable.of_bound hX.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    unfold X
    split <;> simp

  have he (l : ℤ) : (∫ ω, mark p q m E (l-r,r) ω ∂iid μ) = ∫ ω, X l ω ∂iid μ := by
    have ht := iid_translate μ (l-r,r)
    have ht' := integral_map (μ := iid μ) (f := X l) ht.measurable.aemeasurable
      (by rw [ht.map_eq]; exact (hi l).aestronglyMeasurable)
    rw [ht.map_eq] at ht'
    rw [ht']
    simp only [mark, terminalColumn, dite_eq_left hr, X, Y]
  simp_rw [he]
  rw [← integral_finsetSum _ fun l _ => hi l]
  refine (integral_mono (integrable_finsetSum _ fun l _ => hi l)
    (integrable_const (E.card : ℝ)) (fun ω => count_shifts S E r (Y ω))).trans_eq ?_
  simp

theorem markSum_second_moment (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (E : Finset ℤ) :
    (∫ ω, markSum μ p q m E ω ^ 2 ∂iid μ) ≤ (m : ℝ) * E.card := by
  refine (markSum_square hμ p q m E).2.trans ?_
  have hf : Function.Injective (fun t : ℤ × ℤ => (t.2-t.1,t.1)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [Prod.mk.injEq] at *
    omega
  rw [markSites, Finset.sum_image hf.injOn, Finset.sum_product]
  refine (Finset.sum_le_sum fun r hr =>
    marks_per_row μ p q (Finset.mem_Ico.mp hr).2 E (Finset.Ico 0 m)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico, sub_zero]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hm.le]

end LPP.LowerTail
