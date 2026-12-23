module

public import LPP.Stationary.Output
import Mathlib.Tactic.Linarith

/-!
# Single-column perturbations of the measurable output, pp. 32–34

A bounded perturbation preserves boundedness of the set of scores in
both directions. Hence the monotonicity and continuity along each segment
hold on the whole real line, even on exceptional samples. For profiles at
a finite depth the maxima are attained simultaneously for all real inputs.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {ω : Environment} {h g : ℤ → ℝ} {s : ℕ} {i l : ℤ} {A B : ℝ}

theorem output_le_add_of_bound (ω : Environment) (s : ℕ)
    (hB : 0 ≤ B) (hup : ∀ k ≥ i, g k ≤ h k + B)
    (hdown : ∀ k ≥ i, h k ≤ g k + A) :
    output ω g s i ≤ output ω h s i + B := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simpa using hup i le_rfl
  rw [output_pos _ _ hs, output_pos _ _ hs]
  let : Nonempty {k : ℤ // i ≤ k} := ⟨⟨i, le_rfl⟩⟩
  let U := fun (f : ℤ → ℝ) (k : {k : ℤ // i ≤ k}) ↦ originValue ω hs k.2 + f k.1
  change (⨆ k, U g k) ≤ (⨆ k, U h k) + B
  by_cases hb : BddAbove (Set.range (U h))
  · refine ciSup_le fun k ↦ le_trans ?_ (add_le_add (le_ciSup hb k) le_rfl)
    unfold U
    rw [add_assoc]
    exact add_le_add le_rfl (hup _ k.2)
  have hb' : ¬ BddAbove (Set.range (U g)) := by
    rintro ⟨M, hM⟩
    apply hb
    refine ⟨M + A, ?_⟩
    rintro _ ⟨k, rfl⟩
    refine le_trans ?_ (add_le_add (show U g k ≤ M from hM ⟨k, rfl⟩) le_rfl)
    unfold U
    rw [add_assoc]
    exact add_le_add le_rfl (hdown _ k.2)
  rw [Real.iSup_of_not_bddAbove hb', Real.iSup_of_not_bddAbove hb]
  simpa using hB

theorem output_abs_sub_le (ω : Environment) (s : ℕ)
    (hc : ∀ k ≥ i, |g k - h k| ≤ B) :
    |output ω g s i - output ω h s i| ≤ B := by
  have hB := (abs_nonneg _).trans (hc i le_rfl)
  have hup (k : ℤ) (hk : i ≤ k) := sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hc k hk)).1
  have hdown (k : ℤ) (hk : i ≤ k) := sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hc k hk)).2
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (output_le_add_of_bound ω s hB hup hdown),
    sub_le_iff_le_add'.mpr (output_le_add_of_bound ω s hB hdown hup)⟩

theorem segment_abs_sub_le (h : ℤ → ℝ) (l : ℤ) (x y : ℝ) (k : ℤ) :
    |segment h l x k - segment h l y k| ≤ |x - y| := by
  unfold segment
  split_ifs <;> simp

theorem monotone_output_segment (ω : Environment) (h : ℤ → ℝ) (l : ℤ) (s : ℕ) (i : ℤ) :
    Monotone (fun x ↦ output ω (segment h l x) s i) := by
  intro x y hxy
  have hb (k : ℤ) (_ : i ≤ k) : segment h l y k ≤ segment h l x k + |y - x| :=
    sub_le_iff_le_add'.mp (abs_le.mp (segment_abs_sub_le h l y x k)).2
  have hu (k : ℤ) (_ : i ≤ k) : segment h l x k ≤ segment h l y k + 0 := by
    rw [add_zero]
    exact segment_le h l hxy k
  simpa using output_le_add_of_bound ω s le_rfl hu hb

theorem lipschitzWith_output_segment (ω : Environment) (h : ℤ → ℝ) (l : ℤ)
    (s : ℕ) (i : ℤ) :
    LipschitzWith 1 (fun x ↦ output ω (segment h l x) s i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  exact output_abs_sub_le ω s fun k _ ↦ segment_abs_sub_le h l x y k

theorem continuous_output_segment (ω : Environment) (h : ℤ → ℝ) (l : ℤ) (s : ℕ) (i : ℤ) :
    Continuous (fun x ↦ output ω (segment h l x) s i) :=
  (lipschitzWith_output_segment ω h l s i).continuous

/-- A cutoff uniform over each bounded family of perturbed inputs.
The cutoff may depend on the radius of the family. -/
def HasCutoff (ω : Environment) (h : ℤ → ℝ) (s : ℕ) (i : ℤ) : Prop :=
  ∀ C : ℝ, ∃ R : ℤ, i ≤ R ∧ ∀ g : ℤ → ℝ,
    (∀ k ≥ i, |g k - h k| ≤ C) →
    ∃ v, IsOutput ω g s i v ∧
      ∀ hs : 0 < s, ∀ k : ℤ, R < k → ∀ hik : i ≤ k,
        originValue ω hs hik + g k < v

theorem HasCutoff.perturb (ho : HasCutoff ω h s i) (hb : ∀ k ≥ i, |g k - h k| ≤ B) :
    HasCutoff ω g s i := by
  intro C
  obtain ⟨R, hR, hr⟩ := ho (C + B)
  refine ⟨R, hR, fun f hf ↦ hr f fun k hk ↦ ?_⟩
  exact (abs_sub_le _ (g k) _).trans (add_le_add (hf k hk) (hb k hk))

theorem HasCutoff.isOutput (ho : HasCutoff ω h s i) :
    IsOutput ω h s i (output ω h s i) := by
  obtain ⟨_, _, hr⟩ := ho 0
  obtain ⟨_, hv, _⟩ := hr h (by intros; simp)
  exact hv.at_output

theorem HasCutoff.change_site {x : ℝ} (ho : HasCutoff ω (segment h l x) s i) (y : ℝ) :
    HasCutoff ω (segment h l y) s i :=
  ho.perturb fun k _ ↦ segment_abs_sub_le h l y x k

theorem HasCutoff.segment (ho : HasCutoff ω h s i)
    (hb : ∀ k ≥ i, |h (k - 1) + 1 - h k| ≤ B) (l : ℤ) (x : ℝ) :
    HasCutoff ω (Stationary.segment h l x) s i := by
  refine HasCutoff.change_site (x := h l) (ho.perturb (B := B) ?_) x
  have hB := (abs_nonneg _).trans (hb i le_rfl)
  intro k hk
  unfold Stationary.segment
  split_ifs with hkl he
  · simpa using hB
  · subst k
    simpa using hB
  · exact hb k hk

theorem ae_profile_cutoff {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, ∀ r : ℤ, r ≤ 0 → ∀ (s : ℕ) (i : ℤ),
      HasCutoff (translate (0, r) ω) (fun k ↦ profile p (Shape.price μ p) ω (k, r)) s i :=
  ae_perturbed_output hμ hp

/-- One full-measure event covers the whole real line, all perturbed columns,
all output columns, and every pair of row depths. -/
theorem ae_profile_segment_cutoff {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, ∀ (t s : ℕ) (i l : ℤ) (x : ℝ),
      HasCutoff (translate (0, -(t : ℤ)) ω)
        (segment (fun k ↦ profile p (Shape.price μ p) ω (k, -(t : ℤ))) l x) s i := by
  have hm : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hμ.support]
    exact Measure.support_mem_ae
  have hpos : 0 ≤ p := (integral_nonneg_of_ae (hm.mono fun _ ht ↦ ht.1)).trans hp.le
  filter_upwards [ae_profile_cutoff hμ hp, ae_optimal hμ hp, hμ.ae_weights] with ω ht ho hw
  intro t s i l x
  refine (ht (-(t : ℤ)) (by omega) s i).segment (B := p + t + 1) ?_ l x
  intro k _
  have h₁ := ho.adjacent hw hpos k t
  rw [abs_of_nonneg (by linarith only [h₁.1])]
  linarith only [h₁.2]

end LPP.Stationary

