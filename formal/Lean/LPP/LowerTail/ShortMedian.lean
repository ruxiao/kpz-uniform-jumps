module

public import LPP.LowerTail.Short
public import LPP.LowerTail.FreeUnique
public import LPP.LowerTail.EscapeCrossing
import Mathlib.Tactic.Linarith

/-!
# Integer medians of the optimal free terminal, p. 41

The first maximizing displacement is a measurable function of the weights
in the slab. It agrees almost surely with the unique optimal displacement.
The least integer whose closed lower side has mass at least one half is
a median, including when all mass is concentrated at one displacement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace LPP.LowerTail
open Shape

theorem firstWitness_exists (P : ℕ → Prop) : ∃ n, P n ∨ ¬ ∃ k, P k := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The least witness, returning zero if the event does not occur. -/
def firstWitness (P : ℕ → Prop) : ℕ := Nat.find (firstWitness_exists P)

theorem firstWitness_spec {P : ℕ → Prop} (h : ∃ k, P k) : P (firstWitness P) := by
  classical
  exact (Nat.find_spec (firstWitness_exists P)).resolve_right (not_not.mpr h)

theorem firstWitness_le {P : ℕ → Prop} {k : ℕ} (hk : P k) : firstWitness P ≤ k := by
  classical
  exact Nat.find_min' (firstWitness_exists P) (Or.inl hk)

theorem measurable_firstWitness {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℕ → Prop}
    (hp : ∀ k, MeasurableSet {ω | P ω k}) : Measurable (fun ω => firstWitness (P ω)) := by
  classical
  have he : {ω | ∃ k, P ω k} = ⋃ k, {ω | P ω k} := by ext; simp
  have hm : MeasurableSet {ω | ∃ k, P ω k} := he ▸ MeasurableSet.iUnion hp
  exact measurable_find (p := fun ω n => P ω n ∨ ¬ ∃ k, P ω k)
    (fun ω => firstWitness_exists (P ω)) fun n => (hp n).union hm.compl

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ}

/-- The optimal free terminal column, with the origin as starting point. -/
def freeTerminal (p q : ℝ) (hm : 0 < m) (ω : Site → ℝ) : ℕ :=
  firstWitness fun j => ∀ k : ℕ, endpointValue ω p q hm (Int.natCast_nonneg k) ≤
    endpointValue ω p q hm (Int.natCast_nonneg j)

theorem measurable_freeTerminal_of_rows {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Site → ℝ}
    (p q : ℝ) (hm : 0 < m)
    (hw : ∀ v : Site, 0 ≤ v.2 → v.2 < m → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => freeTerminal p q hm (W ω)) := by
  have he (j : ℕ) : Measurable (fun ω => endpointValue (W ω) p q hm (Int.natCast_nonneg j)) :=
    measurable_rowValue_of_rows (W := W) p q _
      (fun v hv hv' => hw v hv (by dsimp at hv'; omega))
  unfold freeTerminal
  apply measurable_firstWitness
  intro j
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le (he k) (he j)

theorem measurable_freeTerminal (p q : ℝ) (hm : 0 < m) : Measurable (freeTerminal p q hm) :=
  measurable_freeTerminal_of_rows (W := id) p q hm (fun v _ _ => measurable_pi_apply v)

theorem freeTerminal_congr_rows {ω η : Site → ℝ} (p q : ℝ) (hm : 0 < m)
    (he : ∀ v : Site, 0 ≤ v.2 → v.2 < m → ω v = η v) :
    freeTerminal p q hm ω = freeTerminal p q hm η := by
  unfold freeTerminal
  simp_rw [endpointValue_congr_rows p q hm _ he]

theorem freeTerminal_score (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, freeScore p (price μ p) hm ω =
      endpointValue ω p (price μ p) hm (Int.natCast_nonneg (freeTerminal p (price μ p) hm ω)) := by
  filter_upwards [(freeScore_spec hμ hp hm).1, freeScore_attained hμ hp hm] with ω he ha
  have hu := (free_le_iff he _).mp le_rfl
  obtain ⟨j, hj⟩ := ha
  let X := fun k : ℕ => endpointValue ω p (price μ p) hm (Int.natCast_nonneg k)
  have hmax : ∃ l : ℕ, ∀ k, X k ≤ X l := ⟨j, fun k => (hu k).trans_eq hj⟩
  exact le_antisymm (hj.trans_le (firstWitness_spec hmax j)) (hu _)

theorem freeTerminal_unique (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, ∀ j : ℕ, freeScore p (price μ p) hm ω =
      endpointValue ω p (price μ p) hm (Int.natCast_nonneg j) ↔
        j = freeTerminal p (price μ p) hm ω := by
  filter_upwards [freeTerminal_score hμ hp hm, ae_rowValue_injective hμ p (price μ p)]
    with ω he hu
  intro j
  constructor
  · intro hj
    unfold endpointValue at hj he
    have h := hu _ _ _ _ _ (hj.symm.trans he)
    exact Int.ofNat_inj.mp (congrArg Prod.fst h)
  · rintro rfl
    exact he

section Median

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

def natMedian (ν : Measure Ω) (X : Ω → ℕ) : ℕ :=
  sInf {k : ℕ | 1 / 2 ≤ ν.real {ω | X ω ≤ k}}

theorem natMedian_spec (ν : Measure Ω) [IsProbabilityMeasure ν] {X : Ω → ℕ}
    (hx : Measurable X) :
    1 / 2 ≤ ν.real {ω | X ω ≤ natMedian ν X} ∧
    1 / 2 ≤ ν.real {ω | natMedian ν X ≤ X ω} := by
  let S (k : ℕ) := {ω | X ω ≤ k}
  have hs : Monotone S := fun _ _ h _ hω => le_trans hω h
  have hu : ⋃ k, S k = univ :=
    eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨X ω, le_refl (X ω)⟩
  have ht : Tendsto (fun k => ν.real (S k)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := ν) hs
    rw [hu, measure_univ] at h
    simpa only [ENNReal.toReal_one, measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  constructor
  · exact Nat.sInf_mem (s := {n : ℕ | 1 / 2 ≤ ν.real (S n)}) ⟨k, le_of_lt hk⟩
  · have hl : ν.real {ω | X ω < natMedian ν X} ≤ 1 / 2 := by
      cases hm : natMedian ν X with
      | zero => simp
      | succ n =>
        simp only [Nat.lt_succ_iff]
        by_contra! h
        have hn : natMedian ν X ≤ n := Nat.sInf_le
          (s := {j : ℕ | 1 / 2 ≤ ν.real (S j)}) h.le
        omega
    have he : {ω | natMedian ν X ≤ X ω} = {ω | X ω < natMedian ν X}ᶜ := by
      ext
      simp
    rw [he, probReal_compl_eq_one_sub (measurableSet_lt hx measurable_const)]
    linarith only [hl]

end Median

/-- A deterministic nonnegative integer median of the free optimal terminal. -/
def freeMedian (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) : ℕ :=
  natMedian (iid μ) (freeTerminal p (price μ p) hm)

theorem freeMedian_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) :
    1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hm ω ≤ freeMedian μ p hm} ∧
    1 / 2 ≤ (iid μ).real {ω | freeMedian μ p hm ≤ freeTerminal p (price μ p) hm ω} :=
  natMedian_spec (iid μ) (measurable_freeTerminal ..)

variable {r : ℤ}

/-- If a set contains at least half the terminal law, it admits a connection
of score at least `-64 A_m` with probability at least one quarter. -/
theorem short_reachesScore_of_terminal (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ 4 * m) {S : Set ℕ}
    (hs : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hr ω ∈ S}) :
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr S (-(64 * costScale μ p hm))) := by
  let U := freeScore p (price μ p) hr
  let A := costScale μ p hm
  let T := {ω | freeTerminal p (price μ p) hr ω ∈ S}
  let B := {ω | 64 * A ≤ |U ω|}
  let E := reachesScore p (price μ p) hr S (-(64 * A))
  have hA : 0 < A := costScale_pos hμ hp hm
  have hb : (iid μ).real B ≤ 1 / 4 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (freeScore_spec hμ hp hr).2.1.abs (64 * A)
    apply le_of_mul_le_mul_left _ (show 0 < 64 * A by positivity)
    exact hmarkov.trans ((freeAbsMean_short hμ hp hm hr hrm).trans_eq (by unfold A; ring))
  have he : (iid μ).real T ≤ (iid μ).real (E ∪ B) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [freeTerminal_score hμ hp hr] with ω hω
    intro ht
    by_cases hu : 64 * A ≤ |U ω|
    · exact Or.inr hu
    · refine Or.inl ⟨_, ht, ?_⟩
      rw [← hω]
      exact (abs_lt.mp (lt_of_not_ge hu)).1.le
  have h := hs.trans (he.trans (measureReal_union_le _ _))
  change 1 / 4 ≤ (iid μ).real E
  linarith only [h, hb]

theorem short_reachesScore_median (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ 4 * m) :
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr (Iic (freeMedian μ p hr))
      (-(64 * costScale μ p hm))) ∧
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr (Ici (freeMedian μ p hr))
      (-(64 * costScale μ p hm))) :=
  ⟨short_reachesScore_of_terminal hμ hp hm hr hrm (freeMedian_spec μ p hr).1,
    short_reachesScore_of_terminal hμ hp hm hr hrm (freeMedian_spec μ p hr).2⟩

end LPP.LowerTail
