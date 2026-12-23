module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bounded differences on a finite product

The inequality proved here applies to the concentration step on p. 30 with one
coordinate per layer. Fixing all but one coordinate gives a variable with range
of width at most one. Hoeffding's lemma bounds its centered moment generating
function. Averaging over that coordinate preserves the oscillation bounds for
the remaining ones.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section

namespace LPP.Shape

private theorem abs_integral_bound {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {W : X → ℝ} {C : ℝ} (hb : ∀ x, |W x| ≤ C) :
    |∫ x, W x ∂ν| ≤ C := by
  have h : ∀ᵐ x ∂ν, ‖W x‖ ≤ C := ae_of_all _ fun x ↦ by simpa using hb x
  simpa using norm_integral_le_of_norm_le_const h

/-- A variable of oscillation at most one takes values in an interval
of length one, even when it has no minimum. -/
private theorem unit_mgf {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (W : X → ℝ) (hm : Measurable W) (C : ℝ)
    (hb : ∀ x, |W x| ≤ C) (hosc : ∀ x y, |W x - W y| ≤ 1) :
    HasSubgaussianMGF (fun x ↦ W x - ∫ y, W y ∂ν) (1 / 4) ν := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ν
  let a := sInf (range W)
  have hlow : BddBelow (range W) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (hb x)).1
  have hi : ∀ᵐ x ∂ν, W x ∈ Icc a (a + 1) := by
    refine ae_of_all _ fun x ↦ ⟨csInf_le hlow ⟨x, rfl⟩, ?_⟩
    rw [← sub_le_iff_le_add]
    refine le_csInf (range_nonempty W) ?_
    rintro _ ⟨y, rfl⟩
    linarith only [(abs_le.mp (hosc x y)).2]
  have h := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hi
  rw [show a + 1 - a = 1 by ring, nnNorm_one, div_pow, one_pow] at h
  norm_num at h
  exact h

/-- Separate the fluctuation in the first coordinate from that of its average. -/
private theorem split_mgf {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (μ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (G : X × Y → ℝ) (hm : Measurable G) (C : ℝ) (hb : ∀ p, |G p| ≤ C)
    (hosc : ∀ y x z, |G (x, y) - G (z, y)| ≤ 1) (a : ℝ≥0)
    (hY : let H := fun y ↦ ∫ x, G (x, y) ∂ν
          HasSubgaussianMGF (fun y ↦ H y - ∫ z, H z ∂μ) a μ) :
    HasSubgaussianMGF (fun p ↦ G p - ∫ q, G q ∂ν.prod μ) (1 / 4 + a) (ν.prod μ) := by
  let H := fun y ↦ ∫ x, G (x, y) ∂ν
  change HasSubgaussianMGF (fun y ↦ H y - ∫ z, H z ∂μ) a μ at hY
  have hb' : ∀ᵐ p ∂ν.prod μ, G p ∈ Icc (-C) C := ae_of_all _ fun p ↦ abs_le.mp (hb p)
  have hall := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb'
  have hE : (∫ p, G p ∂ν.prod μ) = ∫ z, H z ∂μ :=
    integral_prod_symm G (Integrable.of_mem_Icc (-C) C hm.aemeasurable hb')
  refine ⟨hall.integrable_exp_mul, fun t ↦ ?_⟩
  rw [mgf, integral_prod_symm _ (hall.integrable_exp_mul t)]
  let d : ℝ := ((1 / 4 : ℝ≥0) : ℝ) * t ^ 2 / 2
  calc
    _ ≤ ∫ y, Real.exp d * Real.exp (t * (H y - ∫ z, H z ∂μ)) ∂μ := by
      refine integral_mono (hall.integrable_exp_mul t).integral_prod_right
        ((hY.integrable_exp_mul t).const_mul _) fun y ↦ ?_
      have hX := unit_mgf ν (fun x ↦ G (x, y)) (hm.comp measurable_prodMk_right)
        C (fun x ↦ hb _) (hosc y)
      have heq (x : X) :
          Real.exp (t * (G (x, y) - ∫ q, G q ∂ν.prod μ)) =
          Real.exp (t * (G (x, y) - H y)) * Real.exp (t * (H y - ∫ z, H z ∂μ)) := by
        rw [hE, ← Real.exp_add]
        congr 1
        ring
      simp_rw [heq]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hX.mgf_le t) (Real.exp_pos _).le
    _ ≤ Real.exp d * Real.exp ((a : ℝ) * t ^ 2 / 2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hY.mgf_le t) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      unfold d
      push_cast
      ring

private theorem bounded_mgf {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {n : ℕ} (F : (Fin n → Ω) → ℝ) (hm : Measurable F)
    (C : ℝ) (hb : ∀ v, |F v| ≤ C)
    (hlip : ∀ (i : Fin n) (v w : Fin n → Ω),
      (∀ j, j ≠ i → v j = w j) → |F v - F w| ≤ 1) :
    HasSubgaussianMGF (fun v ↦ F v - ∫ u, F u ∂Measure.pi (fun _ : Fin n ↦ ν))
      ((n : ℝ≥0) / 4) (Measure.pi (fun _ : Fin n ↦ ν)) := by
  induction n with
  | zero =>
    let x : Fin 0 → Ω := Fin.elim0
    have hf : F = fun _ ↦ F x := funext fun v ↦ congrArg F (Subsingleton.elim v x)
    rw [hf]
    simp [HasSubgaussianMGF.fun_zero]
  | succ n ih =>
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    let Q := Measure.pi (fun _ : Fin (n + 1) ↦ ν)
    let e : Ω × (Fin n → Ω) ≃ᵐ (Fin (n + 1) → Ω) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0).symm
    have he : MeasurePreserving e.symm Q (ν.prod P) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    let G := F ∘ e
    have hg : Measurable G := hm.comp e.measurable
    have h₀ (x : Ω) (v : Fin n → Ω) : e (x, v) 0 = x :=
      Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) ↦ Ω) 0 x v
    have hs (x : Ω) (v : Fin n → Ω) (j : Fin n) :
        e (x, v) ((0 : Fin (n + 1)).succAbove j) = v j :=
      Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) ↦ Ω) 0 x v j
    have hg0 : ∀ y x z, |G (x, y) - G (z, y)| ≤ 1 := by
      intro y x z
      apply hlip 0
      rw [Fin.forall_iff_succAbove 0]
      refine ⟨fun h ↦ (h rfl).elim, fun j _ ↦ ?_⟩
      rw [hs, hs]
    let H := fun y ↦ ∫ x, G (x, y) ∂ν
    have hH : Measurable H := (hg.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
    have hHC : ∀ y, |H y| ≤ C := fun y ↦
      abs_integral_bound ν (W := fun x ↦ G (x, y)) (fun x ↦ hb _)
    have hgi (v : Fin n → Ω) : Integrable (fun x ↦ G (x, v)) ν :=
      Integrable.of_mem_Icc (-C) C (hg.comp measurable_prodMk_right).aemeasurable
        (ae_of_all _ fun x ↦ abs_le.mp (hb _))
    have hHi : ∀ (i : Fin n) (v w : Fin n → Ω),
        (∀ j, j ≠ i → v j = w j) → |H v - H w| ≤ 1 := by
      intro i v w hv
      unfold H
      rw [← integral_sub (hgi v) (hgi w)]
      apply abs_integral_bound ν
      intro x
      apply hlip ((0 : Fin (n + 1)).succAbove i)
      rw [Fin.forall_iff_succAbove 0]
      constructor
      · intro _
        rw [h₀, h₀]
      · intro j hj
        rw [hs, hs]
        exact hv j (fun h ↦ hj (congrArg (Fin.succAbove 0) h))
    have hstep := split_mgf ν P G hg C (fun _ ↦ hb _) hg0 _ (ih H hH hHC hHi)
    have hmean : (∫ p, G p ∂ν.prod P) = ∫ v, F v ∂Q := (he.symm _).integral_comp' F
    rw [hmean, ← he.map_eq] at hstep
    have hmapped := HasSubgaussianMGF.of_map (μ := Q) he.measurable.aemeasurable hstep
    have c : (1 : ℝ≥0) / 4 + n / 4 = (↑(n + 1 : ℕ) : ℝ≥0) / 4 := by
      rw [← add_div, Nat.cast_add, Nat.cast_one, add_comm]
    simpa only [Function.comp_def, G, MeasurableEquiv.apply_symm_apply, c] using hmapped

/-- McDiarmid's two-sided bound for a bounded measurable function with
oscillation at most one in each of its independent coordinates. -/
theorem bounded_differences {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) (F : (Fin n → Ω) → ℝ)
    (hm : Measurable F) (C : ℝ) (hb : ∀ v, |F v| ≤ C)
    (hlip : ∀ (i : Fin n) (v w : Fin n → Ω),
      (∀ j, j ≠ i → v j = w j) → |F v - F w| ≤ 1) (t : ℝ) (ht : 0 < t) :
    let P := Measure.pi (fun _ : Fin n ↦ ν)
    P {v | t < |F v - ∫ u, F u ∂P|} ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / (n : ℝ))) := by
  let P := Measure.pi (fun _ : Fin n ↦ ν)
  let X := fun v ↦ F v - ∫ u, F u ∂P
  have h : HasSubgaussianMGF X ((n : ℝ≥0) / 4) P := bounded_mgf ν F hm C hb hlip
  change P {v | t < |X v|} ≤ _
  rw [← ofReal_measureReal (measure_ne_top P _)]
  apply ENNReal.ofReal_le_ofReal
  have hsub : {v | t < |X v|} ⊆ {v | t ≤ X v} ∪ {v | t ≤ (-X) v} := by
    intro v hv
    change t < |X v| at hv
    change t ≤ X v ∨ t ≤ -X v
    by_contra! hh
    exact hv.not_ge (abs_le.mpr ⟨by linarith only [hh.2], hh.1.le⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h.measure_ge_le ht.le) (h.neg.measure_ge_le ht.le)).trans_eq ?_))
  rw [← two_mul]
  congr 2
  push_cast
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

end LPP.Shape
