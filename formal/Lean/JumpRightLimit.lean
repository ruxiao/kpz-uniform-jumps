import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

noncomputable section
open Classical MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KpzJumpAudit

/-- Guard the countable path on the exceptional event where order fails. -/
def ratOrdered (u : ℚ → ℝ) : ℚ → ℝ := if Monotone u then u else fun _ => 0

theorem ratOrdered_mono (u : ℚ → ℝ) : Monotone (ratOrdered u) := by
  unfold ratOrdered
  split
  · assumption
  · exact monotone_const

theorem ratOrdered_eq {u : ℚ → ℝ} (hu : Monotone u) : ratOrdered u = u := ite_eq_left hu

/-- The upper, right-continuous version built from rational slopes. -/
def ratRight (u : ℚ → ℝ) (x : ℝ) : ℝ :=
  ⨅ q : {q : ℚ // x < (q:ℝ)}, ratOrdered u q

theorem ratRight_bdd (u : ℚ → ℝ) (x : ℝ) :
    BddBelow (Set.range fun q : {q : ℚ // x < (q:ℝ)} => ratOrdered u q) := by
  obtain ⟨r, hr⟩ := exists_rat_lt x
  refine ⟨ratOrdered u r, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact ratOrdered_mono u (Rat.cast_le (K := ℝ) |>.mp (hr.trans q.2).le)

theorem ratRight_le (u : ℚ → ℝ) {x : ℝ} {q : ℚ} (h : x < (q:ℝ)) :
    ratRight u x ≤ ratOrdered u q := ciInf_le (ratRight_bdd u x) ⟨q, h⟩

theorem le_ratRight (u : ℚ → ℝ) {x c : ℝ}
    (h : ∀ q : ℚ, x < (q:ℝ) → c ≤ ratOrdered u q) : c ≤ ratRight u x := by
  obtain ⟨r, hr⟩ := exists_rat_gt x
  have : Nonempty {q : ℚ // x < (q:ℝ)} := ⟨⟨r, hr⟩⟩
  exact le_ciInf fun q => h q q.2

theorem ratRight_mono (u : ℚ → ℝ) : Monotone (ratRight u) :=
  fun _ _ h => le_ratRight u fun _ hq => ratRight_le u (h.trans_lt hq)

theorem ratRight_rightLim (u : ℚ → ℝ) (x : ℝ) :
    Function.rightLim (ratRight u) x = ratRight u x := by
  refine le_antisymm (le_ratRight u ?_) ((ratRight_mono u).le_rightLim le_rfl)
  intro q hq
  obtain ⟨y, hxy, hyq⟩ := exists_between hq
  exact ((ratRight_mono u).rightLim_le hxy).trans (ratRight_le u hyq)

theorem ratRight_continuousWithinAt (u : ℚ → ℝ) (x : ℝ) :
    ContinuousWithinAt (ratRight u) (Ici x) x :=
  continuousWithinAt_Ioi_iff_Ici.mp
    ((ratRight_mono u).continuousWithinAt_Ioi_iff_rightLim_eq.mpr (ratRight_rightLim u x))

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_ratOrdered (u : Ω → ℚ → ℝ) (hu : ∀ q, Measurable fun ω => u ω q)
    (q : ℚ) : Measurable fun ω => ratOrdered (u ω) q := by
  have hm : MeasurableSet {ω | Monotone (u ω)} := by
    unfold Monotone
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => measurableSet_le (hu a) (hu b)
  simp only [ratOrdered, ite_apply]
  exact Measurable.ite hm (hu q) measurable_const

/-- Joint measurability in the environment and the real slope follows
from a countable description of each strict sublevel set. -/
theorem measurable_ratRight (u : Ω → ℚ → ℝ) (hu : ∀ q, Measurable fun ω => u ω q) :
    Measurable fun p : Ω × ℝ => ratRight (u p.1) p.2 := by
  apply measurable_of_Iio
  intro c
  have he : (fun p : Ω × ℝ => ratRight (u p.1) p.2) ⁻¹' Iio c =
      ⋃ q : ℚ, {p : Ω × ℝ | p.2 < (q:ℝ)} ∩ {p | ratOrdered (u p.1) q < c} := by
    ext p
    change ratRight (u p.1) p.2 < c ↔ _
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra! h'
      exact (le_ratRight _ h').not_gt h
    · rintro ⟨q, hq, h⟩
      exact (ratRight_le _ hq).trans_lt h
  rw [he]
  exact MeasurableSet.iUnion fun q => (measurableSet_lt measurable_snd measurable_const).inter
    (measurableSet_lt ((measurable_ratOrdered u hu q).comp measurable_fst) measurable_const)

/-- Joint measurability of the left limits by the same countable device. -/
theorem measurable_mono_leftLim (f : Ω → ℝ → ℝ) (hm : ∀ x, Measurable fun ω => f ω x)
    (ho : ∀ ω, Monotone (f ω)) :
    Measurable fun p : Ω × ℝ => Function.leftLim (f p.1) p.2 := by
  apply measurable_of_Ioi
  intro c
  have he : (fun p : Ω × ℝ => Function.leftLim (f p.1) p.2) ⁻¹' Ioi c =
      ⋃ q : ℚ, {p : Ω × ℝ | (q:ℝ) < p.2} ∩ {p | c < f p.1 q} := by
    ext p
    change c < Function.leftLim (f p.1) p.2 ↔ _
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra! h'
      rw [(ho _).leftLim_eq_sSup] at h
      apply h.not_ge
      apply csSup_le (Set.image_nonempty.mpr Set.nonempty_Iio)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x < p.2 from hx)
      exact (ho _ hq.le).trans (h' _ hq')
    · rintro ⟨q, hq, h⟩
      exact h.trans_le ((ho _).le_leftLim hq)
  rw [he]
  exact MeasurableSet.iUnion fun q => (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_const ((hm q).comp measurable_fst))

/-- On any compact interval, a finite set of rational values contains the
entire right extension, with a little room to the right of the endpoint. -/
theorem ratRight_image_finite {u : ℚ → ℝ} (ho : Monotone u) {a b c : ℝ} (hbc : b < c)
    (hf : (u '' {q : ℚ | (q:ℝ) ∈ Icc a c}).Finite) :
    (ratRight u '' Icc a b).Finite := by
  apply hf.subset
  rintro _ ⟨x, hx, rfl⟩
  have hxc := hx.2.trans_lt hbc
  let S := u '' {q : ℚ | (q:ℝ) ∈ Ioo x c}
  have hs : S.Finite := hf.subset (Set.image_mono fun _ h =>
    ⟨hx.1.trans h.1.le, h.2.le⟩)
  obtain ⟨q₀, hq₀⟩ := exists_rat_btwn hxc
  have hn : hs.toFinset.Nonempty := ⟨u q₀, hs.mem_toFinset.mpr ⟨q₀, hq₀, rfl⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image hs.toFinset id hn
  obtain ⟨q, hq, rfl⟩ := hs.mem_toFinset.mp hv
  refine ⟨q, ⟨hx.1.trans hq.1.le, hq.2.le⟩, le_antisymm (le_ratRight u ?_) ?_⟩
  · intro r hr
    rw [ratOrdered_eq ho]
    by_cases hrc : (r:ℝ) < c
    · exact hmin _ (hs.mem_toFinset.mpr ⟨r, ⟨hr, hrc⟩, rfl⟩)
    · exact ho (Rat.cast_le (K := ℝ) |>.mp (hq.2.le.trans (le_of_not_gt hrc)))
  · simpa only [ratOrdered_eq ho] using ratRight_le u hq.1

#print axioms ratRight_image_finite
#print axioms ratRight_continuousWithinAt
#print axioms measurable_ratRight
#print axioms measurable_mono_leftLim
end KpzJumpAudit
