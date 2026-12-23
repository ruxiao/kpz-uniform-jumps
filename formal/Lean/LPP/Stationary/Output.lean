module

public import LPP.Stationary.OriginsSegment
public import LPP.Paths.Rows

/-!
# A measurable version of the row output, pp. 31–34

The supremum ranges over the countable set of admissible origins.
The real supremum defaults to zero for an unbounded set. Equality with
a maximizing score and comparison statements use attained maxima.
Spatial covariance holds for the countable supremum itself.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {ω : Environment} {h : ℤ → ℝ} {s : ℕ} {i j k : ℤ} {v : ℝ}

/-- The row output in adjusted coordinates. The empty sequence of updates
is the identity. -/
def output (ω : Environment) (h : ℤ → ℝ) (s : ℕ) (i : ℤ) : ℝ :=
  if hs : 0 < s then
    ⨆ k : {k : ℤ // i ≤ k}, originValue ω hs k.2 + h k.1
  else h i

@[simp] theorem output_zero (ω : Environment) (h : ℤ → ℝ) (i : ℤ) :
    output ω h 0 i = h i := by simp [output]

theorem output_pos (ω : Environment) (h : ℤ → ℝ) (hs : 0 < s) (i : ℤ) :
    output ω h s i = ⨆ k : {k : ℤ // i ≤ k}, originValue ω hs k.2 + h k.1 :=
  dite_eq_left hs

theorem IsOutput.eq_output (hv : IsOutput ω h s i v) : v = output ω h s i := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simpa using hv
  rw [output_pos _ _ hs]
  obtain ⟨k, hk, he⟩ := hv.attained hs
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨k, hk⟩, he.symm⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hv.le hs j.2

theorem IsOutput.at_output (hv : IsOutput ω h s i v) :
    IsOutput ω h s i (output ω h s i) := hv.eq_output ▸ hv

theorem IsOutput.output_add_const (hv : IsOutput ω h s i v) (c : ℝ) :
    output ω (fun k ↦ h k + c) s i = output ω h s i + c := by
  rw [← hv.eq_output]
  exact (hv.add_const c).eq_output.symm

/-- Joint measurability needs only the rows used by the paths and the
boundary columns reachable from `i`. -/
theorem measurable_output_of_rows {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Environment} {H : Ω → ℤ → ℝ} (s : ℕ) (i : ℤ)
    (hw : ∀ x : Site, -(s : ℤ) ≤ x.2 → x.2 ≤ -1 → Measurable (fun a ↦ W a x))
    (hh : ∀ k ≥ i, Measurable (fun a ↦ H a k)) :
    Measurable (fun a ↦ output (W a) (H a) s i) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp only [output_zero]
    exact hh i le_rfl
  simp only [output_pos _ _ hs, originValue]
  refine Measurable.iSup fun k ↦ Measurable.add (Measurable.add ?_
    (hw (k.1, -1) (by dsimp; omega) le_rfl)) (hh k.1 k.2)
  unfold passage
  exact Measurable.iSup fun a ↦ a.measurable_departure_of_rows hw

theorem measurable_output (s : ℕ) (i : ℤ) :
    Measurable (fun a : Environment × (ℤ → ℝ) ↦ output a.1 a.2 s i) :=
  measurable_output_of_rows s i
    (fun x _ _ ↦ (measurable_pi_apply x).comp measurable_fst)
    (fun k _ ↦ (measurable_pi_apply k).comp measurable_snd)

theorem measurable_output_comp {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Environment} {H : Ω → ℤ → ℝ}
    (hw : Measurable W) (hh : Measurable H) (s : ℕ) (i : ℤ) :
    Measurable (fun a ↦ output (W a) (H a) s i) :=
  (measurable_output s i).comp (hw.prodMk hh)

theorem measurable_segment (l : ℤ) :
    Measurable (fun a : (ℤ → ℝ) × ℝ ↦ segment a.1 l a.2) := by
  refine Measurable.of_eval fun k ↦ ?_
  unfold segment
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_snd
  · exact ((measurable_pi_apply _).comp measurable_fst).add measurable_const

theorem originValue_spatial (ω : Environment) (hs : 0 < s) (hik : i ≤ k) (j : ℤ) :
    originValue (translate (j, 0) ω) hs hik =
      originValue ω hs (add_le_add hik (le_refl j)) := by
  simp [originValue, passage_translate, translate, Prod.mk_add_mk]

/-- Spatial translation reindexes all competitors, even if the maximum is
unattained or the set of competing scores is unbounded. -/
theorem output_spatial (ω : Environment) (h : ℤ → ℝ) (s : ℕ) (i j : ℤ) :
    output (translate (j, 0) ω) (fun k ↦ h (k + j)) s i = output ω h s (i + j) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp
  rw [output_pos _ _ hs, output_pos _ _ hs]
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact ⟨⟨k + j, by omega⟩, by simp only [originValue_spatial]⟩
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact ⟨⟨k - j, by omega⟩, by simp only [originValue_spatial, sub_add_cancel]⟩

theorem IsOutput.spatial (hv : IsOutput ω h s (i + j) v) :
    IsOutput (translate (j, 0) ω) (fun k ↦ h (k + j)) s i v := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simpa using hv
  refine (isOutput_pos hs).mpr ⟨fun k hk ↦ ?_, ?_⟩
  · rw [originValue_spatial]
    exact hv.le _ _
  · obtain ⟨k, hk, he⟩ := hv.attained hs
    exact ⟨k - j, by omega, by simpa only [originValue_spatial, sub_add_cancel] using he⟩

theorem Optimal.output_eq {p q : ℝ} (ho : Optimal p q ω) {r : ℤ} (hr : r ≤ 0)
    (s : ℕ) (i : ℤ) :
    Stationary.output (translate (0, r) ω) (fun k ↦ profile p q ω (k, r)) s i =
      profile p q ω (i, r - s) := (ho.output hr s i).eq_output.symm

theorem Optimal.affine_output_eq {p q : ℝ} (ho : Optimal p q ω) (s : ℕ) (i : ℤ) :
    Stationary.output ω (fun k ↦ -p * k) s i = profile p q ω (i, -(s : ℤ)) :=
  (ho.affine_output s i).eq_output.symm

end LPP.Stationary

