import JumpCombinedTail
import Mathlib.Order.Prod.Lex.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem measurable_stepScore {n : ℕ} {y : Fin (n+1)} (p : Path n y) (b d : ℝ) (i : ℕ) :
    Measurable (fun x : Site n → ℝᵒᵈ => stepScore x b d p i) := by
  unfold stepScore
  have hm : Measurable (fun x : Site n → ℝᵒᵈ => OrderDual.ofDual (x (vertex p (i+1)))) := measurable_pi_apply _
  exact (hm.sub_const b).sub_const _

theorem measurable_prefixScore {n : ℕ} {y : Fin (n+1)} (p : Path n y) (b d : ℝ) (i : ℕ) :
    Measurable (fun x : Site n → ℝᵒᵈ => prefixScore x b d p i) :=
  Finset.measurable_sum _ fun j _ => measurable_stepScore p b d j

theorem prefix_depends {n : ℕ} {y : Fin (n+1)} (p : Path n y) (b d : ℝ) (i : ℕ)
    (hi : i ≤ n) {x x' : Site n → ℝᵒᵈ}
    (h : EqOn x x' {v | layer v ≤ i}) :
    prefixScore x b d p i = prefixScore x' b d p i := by
  unfold prefixScore
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j+1 ≤ i := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hv : layer (vertex p (j+1)) ≤ i := by
    rw [layer_vertex p _ (hji.trans hi)]
    exact hji
  simp [stepScore,h hv]

theorem suffix_depends {n : ℕ} {y : Fin (n+1)} (p : Path n y) (b d : ℝ) (i : ℕ)
    (hi : i ≤ n) {x x' : Site n → ℝᵒᵈ}
    (h : EqOn x x' {v | i < layer v}) :
    prefixScore x b d p n - prefixScore x b d p i =
      prefixScore x' b d p n - prefixScore x' b d p i := by
  rw [prefix_segment x b d p i n hi,prefix_segment x' b d p i n hi]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Ico.mp hj
  have hv : i < layer (vertex p (j+1)) := by
    rw [layer_vertex p _ (Nat.succ_le_of_lt hj'.2)]
    omega
  simp [stepScore,h hv]

abbrev Cut (n : ℕ) := Fin (n+1) ×ₗ Fin (n+1)

def cutLayer {n : ℕ} (j : Cut n) : ℕ := (ofLex j).1.val

theorem cutLayer_mono {n : ℕ} : Monotone (cutLayer (n := n)) :=
  fun _ _ h => Prod.Lex.monotone_fst_ofLex h

/-- Some path (with arbitrary terminal displacement) has a high prefix
ending at the specified antidiagonal site. -/
def prefixAt {n : ℕ} (b d H : ℝ) (j : Cut n) : Set (Site n → ℝᵒᵈ) :=
  {x | ∃ y : Fin (n+1), ∃ p : Path n y, vertex p (cutLayer j) = ofLex j ∧
    H < prefixScore x b d p (cutLayer j)}

/-- A continuation from the specified reachable site loses at most R.
Unreachable sites are assigned the entire event; they cannot be selected. -/
def continuationAt {n : ℕ} (b d R : ℝ) (j : Cut n) : Set (Site n → ℝᵒᵈ) := by
  classical
  exact if ∃ y : Fin (n+1), ∃ p : Path n y, vertex p (cutLayer j) = ofLex j then
    {x | ∃ y : Fin (n+1), ∃ p : Path n y, vertex p (cutLayer j) = ofLex j ∧
      -R ≤ prefixScore x b d p n - prefixScore x b d p (cutLayer j)}
  else univ

def freeHigh {n : ℕ} (b d H : ℝ) : Set (Site n → ℝᵒᵈ) :=
  {x | ∃ y : Fin (n+1), ∃ p : Path n y, H < prefixScore x b d p n}

theorem prefixAt_measurable {n : ℕ} (b d H : ℝ) (j : Cut n) :
    MeasurableSet (prefixAt b d H j) := by
  have h : prefixAt b d H j = ⋃ y : Fin (n+1), ⋃ p : Path n y,
      ⋃ (_ : vertex p (cutLayer j) = ofLex j),
      {x | H < prefixScore x b d p (cutLayer j)} := by ext x; simp [prefixAt]
  rw [h]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun p =>
    MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (measurable_prefixScore p b d _)

theorem continuationAt_measurable {n : ℕ} (b d R : ℝ) (j : Cut n) :
    MeasurableSet (continuationAt b d R j) := by
  classical
  unfold continuationAt
  split
  · have h : {x | ∃ y : Fin (n+1), ∃ p : Path n y, vertex p (cutLayer j) = ofLex j ∧
          -R ≤ prefixScore x b d p n - prefixScore x b d p (cutLayer j)} =
        ⋃ y : Fin (n+1), ⋃ p : Path n y,
        ⋃ (_ : vertex p (cutLayer j) = ofLex j),
          {x | -R ≤ prefixScore x b d p n - prefixScore x b d p (cutLayer j)} := by
      ext x; simp
    rw [h]
    exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun p =>
      MeasurableSet.iUnion fun _ => measurableSet_le measurable_const
        ((measurable_prefixScore p b d n).sub (measurable_prefixScore p b d _))
  · exact MeasurableSet.univ

theorem prefixAt_read {n : ℕ} (b d H : ℝ) (j : Cut n)
    (x x' : Site n → ℝᵒᵈ) (h : EqOn x x' {v | layer v ≤ cutLayer j}) :
    x ∈ prefixAt b d H j ↔ x' ∈ prefixAt b d H j := by
  unfold prefixAt
  simp only [mem_setOf_eq]
  apply exists_congr
  intro y
  apply exists_congr
  intro p
  have hle : cutLayer j ≤ n := Nat.le_of_lt_succ (ofLex j).1.isLt
  rw [prefix_depends p b d (cutLayer j) hle h]

theorem continuationAt_read {n : ℕ} (b d R : ℝ) (j : Cut n)
    (x x' : Site n → ℝᵒᵈ) (h : EqOn x x' {v | cutLayer j < layer v}) :
    x ∈ continuationAt b d R j ↔ x' ∈ continuationAt b d R j := by
  classical
  unfold continuationAt
  split
  · simp only [mem_setOf_eq]
    apply exists_congr
    intro y
    apply exists_congr
    intro p
    have hle : cutLayer j ≤ n := Nat.le_of_lt_succ (ofLex j).1.isLt
    rw [suffix_depends p b d (cutLayer j) hle h]
  · simp

theorem prefix_continuation_splice {n : ℕ} (b d H R : ℝ) (j : Cut n) :
    prefixAt b d H j ∩ continuationAt b d R j ⊆ freeHigh b d (H-R) := by
  classical
  rintro x ⟨hx,hb⟩
  obtain ⟨z,q,hq,hh⟩ := hx
  have hreach : ∃ y : Fin (n+1), ∃ p : Path n y, vertex p (cutLayer j) = ofLex j := ⟨z,q,hq⟩
  have hb' : ∃ y : Fin (n+1), ∃ p : Path n y, vertex p (cutLayer j) = ofLex j ∧
      -R ≤ prefixScore x b d p n - prefixScore x b d p (cutLayer j) := by
    unfold continuationAt at hb
    rw [if_pos hreach] at hb
    exact hb
  obtain ⟨y,p,hp,hbp⟩ := hb'
  obtain ⟨r,_,hr⟩ := prefix_splice x b d p q (cutLayer j) n
    (Nat.le_of_lt_succ (ofLex j).1.isLt) le_rfl (hp.trans hq.symm)
  exact ⟨y,r,by linarith only [hh,hbp,hr]⟩

/-- The exact first-high-prefix bound for the LPP finite slab. The
probability of successful continuation from each site is explicit;
independence and adaptive first-site choice are derived. -/
theorem first_high_prefix_LPP {n : ℕ} (y : Fin (n+1))
    (μ : Site n → Measure ℝᵒᵈ) [∀ i, IsProbabilityMeasure (μ i)]
    (b d H R : ℝ)
    (hcont : ∀ j : Cut n, (1/2:ℝ) ≤ (Measure.infinitePi μ).real (continuationAt b d R j)) :
    (Measure.infinitePi μ).real (highPrefix y b d H) ≤
      2 * (Measure.infinitePi μ).real (freeHigh (n := n) b d (H-R)) := by
  have hsub : highPrefix y b d H ⊆ ⋃ j : Cut n, prefixAt b d H j := by
    rintro x ⟨p,i,hi,hp⟩
    let j : Cut n := toLex (vertex p i)
    have ht : cutLayer j = i := layer_vertex p i hi
    exact mem_iUnion.mpr ⟨j,y,p,by rw [ht]; rfl,by rw [ht]; exact hp⟩
  have h := first_choice_bound μ (OrderDual.toDual (0:ℝ))
    layer cutLayer cutLayer_mono (prefixAt b d H) (continuationAt b d R)
    (freeHigh b d (H-R)) (1/2)
    (prefixAt_measurable b d H) (continuationAt_measurable b d R)
    (prefixAt_read b d H) (continuationAt_read b d R) hcont
    (fun j => fun x hx => prefix_continuation_splice b d H R j ⟨hx.1.1,hx.2⟩)
  linarith only [measureReal_mono (μ := Measure.infinitePi μ) hsub,h]

#print axioms first_high_prefix_LPP
end KpzJumpAudit.FiniteLPP
