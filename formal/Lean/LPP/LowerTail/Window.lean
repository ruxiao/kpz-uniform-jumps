module

public import LPP.LowerTail.Passage
public import LPP.Shape.Cost
import LPP.Paths.Influence
import Mathlib.Tactic.Linarith

/-!
# Free scores with bounded displacement

Proved. The expected maximum on a finite window is superadditive when both
the height and the width add. For (3.4), pp. 36–37, we first maximize on
the lower slab, then integrate over the independent upper slab.
-/

@[expose] public section

open MeasureTheory

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m l : ℤ}

/-- Join two independent fields along the boundary between rows `m-1` and `m`. -/
def joinRows (m : ℤ) (z : (Site → ℝ) × (Site → ℝ)) (v : Site) : ℝ :=
  if v.2 < m then z.1 v else z.2 v

theorem joinRows_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℤ) :
    MeasurePreserving (joinRows m) ((iid μ).prod (iid μ)) (iid μ) := by
  have hm : Measurable (joinRows m) := by
    apply Measurable.of_eval
    intro w
    by_cases hw : w.2 < m
    · simp only [joinRows, ite_eq_left hw]
      exact (measurable_pi_apply w).comp measurable_fst
    · simp only [joinRows, ite_eq_right hw]
      exact (measurable_pi_apply w).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi (fun _ : Site => μ) ?_⟩
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun w _ => ht w))]
  let P (v : Site) := v.2 < m
  have he : joinRows m ⁻¹' (s : Set Site).pi t =
      ((s.filter P : Finset Site) : Set Site).pi t ×ˢ
        ((s.filter (fun v => ¬P v) : Finset Site) : Set Site).pi t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun w hw => by simpa [joinRows, show w.2 < m from hw.2] using h w hw.1,
        fun w hw => by simpa [joinRows, show ¬w.2 < m from hw.2] using h w hw.1⟩
    · rintro ⟨hl, hu⟩ w hw
      by_cases h : w.2 < m
      · simpa [joinRows, h] using hl w ⟨hw,h⟩
      · simpa [joinRows, h] using hu w ⟨hw,h⟩
  rw [he, Measure.prod_prod, iid, Measure.infinitePi_pi _ (fun w _ => ht w),
    Measure.infinitePi_pi _ (fun w _ => ht w)]
  exact s.prod_filter_mul_prod_filter_not P (fun w => μ (t w))

theorem window_attained (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (N : ℕ) :
    ∃ i : ℕ, i ≤ N ∧
      windowValue ω p q hm N = endpointValue ω p q hm (Int.natCast_nonneg i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin (N + 1) => endpointValue ω p q hm (Int.natCast_nonneg i.val))
  exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩

theorem endpoint_le_window (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) {i N : ℕ} (hi : i ≤ N) :
    endpointValue ω p q hm (Int.natCast_nonneg i) ≤ windowValue ω p q hm N :=
  (windowValue_le_iff _ _ _ _ _ _).mp le_rfl ⟨i,Nat.lt_succ_of_le hi⟩

theorem window_mono (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) :
    Monotone (windowValue ω p q hm) := by
  intro N K hNK
  obtain ⟨i, hi, he⟩ := window_attained ω p q hm N
  rw [he]
  exact endpoint_le_window ω p q hm (hi.trans hNK)

/-- The expected free score with displacement restricted to `0, …, N`. -/
noncomputable def windowMean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) (hm : 0 < m) (N : ℕ) : ℝ :=
  ∫ ω, windowValue ω p q hm N ∂iid μ

theorem measurable_window (p q : ℝ) (hm : 0 < m) (N : ℕ) :
    Measurable (fun ω => windowValue ω p q hm N) :=
  measurable_of_Iic (measurableSet_windowValue_le p q hm N)

theorem integrable_window (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (N : ℕ) :
    Integrable (fun ω => windowValue ω p q hm N) (iid μ) := by
  refine (integrable_finsetSum (Finset.range (N+1))
    (fun i _ => (Shape.integrable_endpoint hμ p q hm (Int.natCast_nonneg i)).abs)).mono'
      (measurable_window p q hm N).aestronglyMeasurable ?_
  filter_upwards with ω
  obtain ⟨i, hi, he⟩ := window_attained ω p q hm N
  rw [Real.norm_eq_abs, he]
  exact Finset.single_le_sum (f := fun i => |endpointValue ω p q hm (Int.natCast_nonneg i)|)
    (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem rowValue_congr {ω η : Site → ℝ} (p q : ℝ) {x y : Site} (h : x ≤ y)
    (he : ∀ v : Site, x.2 ≤ v.2 → v.2 ≤ y.2 → ω v = η v) :
    rowValue ω p q h = rowValue η p q h := by
  have hp : passage ω h = passage η h :=
    le_antisymm (passage_mono_on h fun v hl hu => (he v hl.2 hu.le.2).le)
      (passage_mono_on h fun v hl hu => (he v hl.2 hu.le.2).ge)
  rw [rowValue, rowValue, hp, he y h.2 le_rfl]

theorem endpoint_joinRows (ω η : Site → ℝ) (p q : ℝ) (hm : 0 < m) (hl : 0 < l)
    (i j : ℕ) :
    endpointValue ω p q hm (Int.natCast_nonneg i) +
      endpointValue (translate (i,m) η) p q hl (Int.natCast_nonneg j) ≤
      endpointValue (joinRows m (ω,η)) p q (add_pos hm hl) (Int.natCast_nonneg (i+j)) := by
  let x : Site := (i, m - 1)
  let y : Site := ((i : ℤ) + j, m + l - 1)
  have h : (0 : Site) ≤ x := ⟨Int.natCast_nonneg i, by simp [x]; omega⟩
  have k : north x ≤ y := by simp [Prod.le_def, north, x, y]; omega
  have h₁ : rowValue (joinRows m (ω,η)) p q h = rowValue ω p q h := by
    apply rowValue_congr
    intro v _ hv
    have : v.2 < m := by dsimp [x] at hv; omega
    simp [joinRows, this]
  have h₂ : rowValue (joinRows m (ω,η)) p q k = rowValue η p q k := by
    apply rowValue_congr
    intro v hv _
    have : ¬v.2 < m := by dsimp [north, x] at hv; omega
    simp [joinRows, this]
  have h₃ : endpointValue (translate (i,m) η) p q hl (Int.natCast_nonneg j) =
      rowValue η p q k := by
    simp [endpointValue, rowValue, passage_translate, translate, north, x, y,
      Prod.mk_add_mk, add_comm (j : ℤ) i, show l - 1 + m = m + l - 1 by ring]
  have hs := rowValue_superadditive (joinRows m (ω,η)) p q h k
  rw [h₁, h₂] at hs
  rw [h₃]
  simpa only [endpointValue, x, y, Nat.cast_add] using hs

/-- Proved. Each fixed lower slab chooses a maximizing terminal before
the independent upper slab is averaged. No measurable selector is needed. -/
theorem windowMean_add (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (hl : 0 < l) (N K : ℕ) :
    windowMean μ p q hm N + windowMean μ p q hl K ≤
      windowMean μ p q (add_pos hm hl) (N + K) := by
  let F (z : (Site → ℝ) × (Site → ℝ)) := windowValue (joinRows m z) p q (add_pos hm hl) (N+K)
  have hjoin := joinRows_preserving μ m
  have hi : Integrable F ((iid μ).prod (iid μ)) :=
    (hjoin.integrable_comp (measurable_window p q (add_pos hm hl) (N+K)).aestronglyMeasurable).mpr
      (integrable_window hμ p q _ _)
  have he : windowMean μ p q (add_pos hm hl) (N+K) =
      ∫ ω, ∫ η, F (ω,η) ∂iid μ ∂iid μ := by
    rw [← integral_prod F hi]
    have he := integral_map_of_stronglyMeasurable hjoin.measurable
      (μ := (iid μ).prod (iid μ)) (measurable_window p q (add_pos hm hl) (N+K)).stronglyMeasurable
    rw [hjoin.map_eq] at he
    exact he
  rw [he]
  calc
    _ = ∫ ω, windowValue ω p q hm N + windowMean μ p q hl K ∂iid μ := by
      rw [integral_add (integrable_window hμ p q hm N) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      rfl
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_window hμ p q hm N).add (integrable_const _))
        hi.integral_prod_left
      filter_upwards [hi.prod_right_ae] with ω hω
      obtain ⟨i, hi', he'⟩ := window_attained ω p q hm N
      let Y (η : Site → ℝ) := windowValue (translate (i,m) η) p q hl K
      have ht := iid_translate μ (i,m)
      have hy : Integrable Y (iid μ) :=
        (ht.integrable_comp (measurable_window p q hl K).aestronglyMeasurable).mpr
          (integrable_window hμ p q _ _)
      have heY : windowMean μ p q hl K = ∫ η, Y η ∂iid μ := by
        have h := integral_map_of_stronglyMeasurable ht.measurable (μ := iid μ)
          (measurable_window p q hl K).stronglyMeasurable
        rw [ht.map_eq] at h
        exact h
      change windowValue ω p q hm N + windowMean μ p q hl K ≤ ∫ η, F (ω,η) ∂iid μ
      calc
        _ = ∫ η, windowValue ω p q hm N + Y η ∂iid μ := by
          rw [integral_add (integrable_const _) hy, integral_const, probReal_univ,
            one_smul, heY]
        _ ≤ _ := by
          apply integral_mono ((integrable_const _).add hy) hω
          intro η
          obtain ⟨j,hj,hej⟩ := window_attained (translate (i,m) η) p q hl K
          change windowValue ω p q hm N + windowValue (translate (i,m) η) p q hl K ≤
            windowValue (joinRows m (ω,η)) p q (add_pos hm hl) (N+K)
          rw [he', hej]
          exact (endpoint_joinRows ω η p q hm hl i j).trans
            (endpoint_le_window _ _ _ _ (Nat.add_le_add hi' hj))

/-- Proved. Repeat a bounded window a positive integer number of times. -/
theorem windowMean_mul (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m)
    (N : ℕ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * windowMean μ p q hm N ≤
      windowMean μ p q (mul_pos (Int.natCast_pos.mpr hn) hm) (n * N) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    have h := (add_le_add ih le_rfl).trans
      (windowMean_add hμ p q (mul_pos (Int.natCast_pos.mpr hn) hm) hm (n*N) N)
    simpa only [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul] using h

end LPP.LowerTail
