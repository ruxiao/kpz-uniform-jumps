import JumpBoundaryMeasurable
import JumpPartialReveal
import JumpInsertionGeometry

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit

/-- A padded finite rectangular (or arbitrary finite) presentation.
Each read site's original unchanged and down-shifted addresses must
be inside the raw array. The read grid is enumerated in time order.
Labels of the raw coordinates are pairwise distinct. -/
structure ReadGrid (N M : ℕ) where
  bound : M≤N
  site : Fin M → ℕ×ℤ
  inj : Function.Injective site
  ordered : ∀ j k, (site j).1 < (site k).1 → j.val<k.val
  raw : Fin N → TimeSite
  rawInj : Function.Injective raw
  leftIndex : Fin M → Fin N
  rightIndex : Fin M → Fin N
  leftAddr : ∀ k,raw (leftIndex k)=(((site k).1:ℤ),(site k).2)
  rightAddr : ∀ k,raw (rightIndex k)=(((site k).1:ℤ)-1,(site k).2)

variable {N M : ℕ}

def readWeights (G : ReadGrid N M) (z : Fin N→ℝ) (n : ℕ) (x : ℤ) : ℝ :=
  if h : ∃ i : Fin M,G.site i=(n,x) then z ⟨(Classical.choose h).val,
    lt_of_lt_of_le (Classical.choose h).isLt G.bound⟩ else 0

theorem readWeights_at_site (G : ReadGrid N M) (z : Fin N→ℝ) (i : Fin M) :
    readWeights G z (G.site i).1 (G.site i).2=z ⟨i.val,lt_of_lt_of_le i.isLt G.bound⟩ := by
  unfold readWeights
  have h : ∃ j,G.site j=((G.site i).1,(G.site i).2) := ⟨i,by simp⟩
  rw [dite_eq_left h]
  have H : Classical.choose h=i := G.inj ((Classical.choose_spec h).trans (by simp))
  apply congrArg z
  exact Fin.ext (congrArg (fun j : Fin M => j.val) H)

theorem readWeights_measurable (G : ReadGrid N M) (n : ℕ) (x : ℤ) :
    Measurable (fun z => readWeights G z n x) := by
  unfold readWeights
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem readWeights_prefix (G : ReadGrid N M) (z z' : Fin N→ℝ) (k : Fin M)
    (h : ∀ i : Fin N,i.val<k.val→z i=z' i) (n : ℕ)
    (hn : n<(G.site k).1) : readWeights G z n=readWeights G z' n := by
  funext x
  unfold readWeights
  split
  · rename_i he
    apply h
    have hj := Classical.choose_spec he
    have hlt : (G.site (Classical.choose he)).1<(G.site k).1 := by rw [hj];exact hn
    exact G.ordered _ _ hlt
  · rfl

def gridBoundary (G : ReadGrid N M) (A C : ℤ→Score) (B : ℤ) (z : Fin N→ℝ) (t : ℤ) : ℤ :=
  evolveBoundary A C (readWeights G z) B t.toNat

theorem gridBoundary_monotone (G : ReadGrid N M) (A C : ℤ→Score) (B : ℤ) (z : Fin N→ℝ) :
    Monotone (gridBoundary G A C B z) := by
  intro t s h
  exact evolveBoundary_monotone A C _ B (Int.toNat_le_toNat h)

def gridChoice (G : ReadGrid N M) (A C : ℤ→Score) (B : ℤ)
    (k : Fin M) (z : Fin N→ℝ) : Fin N :=
  if evolveBoundary A C (readWeights G z) B (G.site k).1≤(G.site k).2
  then G.rightIndex k else G.leftIndex k

theorem gridChoice_addr (G : ReadGrid N M) (A C : ℤ→Score) (B : ℤ)
    (k : Fin M) (z : Fin N→ℝ) :
    G.raw (gridChoice G A C B k z)=readShift (gridBoundary G A C B z)
      ((G.site k).1,(G.site k).2) := by
  unfold gridChoice readShift gridBoundary
  simp only [Int.toNat_natCast]
  split
  · rename_i h
    exact G.rightAddr k
  · rename_i h
    exact G.leftAddr k

/-- Exact prefix-measurable adaptive selector for the actual
row-by-row competition. Its injectivity follows from the monotone
boundary, not from treating the shifted read sites as independent
of the array. -/
def competitionSelector (G : ReadGrid N M) (A C : ℤ→Score) (B : ℤ) :
    PartialSelector N M ℝ where
  bound := G.bound
  desired := gridChoice G A C B
  measurable k := by
    unfold gridChoice
    exact Measurable.ite (measurableSet_le
      (evolveBoundary_measurable A C (readWeights G) B (readWeights_measurable G) _)
      measurable_const) measurable_const measurable_const
  depends_prefix k z z' h := by
    unfold gridChoice
    rw [evolveBoundary_prefix A C (readWeights G z) (readWeights G z') B _
      (fun n hn=>readWeights_prefix G z z' k h n hn)]
  distinct z := by
    intro i j h
    have H := congrArg G.raw h
    rw [gridChoice_addr,gridChoice_addr] at H
    have he := readShift_injective _ (gridBoundary_monotone G A C B z) H
    apply G.inj
    apply Prod.ext
    · have hh : ((G.site i).1:ℤ)=((G.site j).1:ℤ) := congrArg (fun a : TimeSite=>a.1) he
      exact_mod_cast hh
    · exact congrArg (fun a : TimeSite=>a.2) he

/-- Real finite-array law of the adaptive competition read construction.
All previously read values, including both winning and losing vertices,
form iid output coordinates. Their original indices are the exact shifted
addresses determined from those same preceding outputs. -/
theorem competition_reveal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G : ReadGrid N M) (A C : ℤ→Score) (B : ℤ) :
    ∃ F : (Fin N→ℝ)→(Fin N→ℝ),
      MeasurePreserving F (Measure.pi fun _ : Fin N=>μ) (Measure.pi fun _ : Fin N=>μ) ∧
      ∀ ω (k : Fin M), readWeights G (F ω) (G.site k).1 (G.site k).2 =
        ω (gridChoice G A C B k (F ω)) := by
  let D := competitionSelector G A C B
  let F := adaptiveShuffle (originalPrefixChoice (extendPartial D)) N
  refine ⟨F,partial_reveal_preserving μ D,?_⟩
  intro ω k
  rw [readWeights_at_site]
  exact partial_reveal_spec D ω k

#print axioms competition_reveal
end KpzJumpAudit
