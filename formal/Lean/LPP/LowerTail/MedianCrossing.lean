module

public import LPP.LowerTail.ShortMedian
public import LPP.LowerTail.Escape
import Mathlib.Tactic.Linarith

/-!
# Crossing two localized connections to a median

Proved, p. 41. A half turn of the left event sends the endpoint back to
the starting row. The right event and the rotated left event are both
increasing. On their intersection the four-point inequality gives a
connection to the chosen column and a free connection from a site in
the specified window of starts.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {p q a : ℝ} {i j y N : ℕ}

/-- Maximum of the free scores from starting columns `0, …, N`. -/
def freeStartMax (p q : ℝ) (hm : 0 < m) (N : ℕ) (ω : Site → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (N + 1) ↦ freeScore p q hm (translate (i.val, 0) ω))

theorem freeStartMax_attained (p q : ℝ) (hm : 0 < m) (N : ℕ) (ω : Site → ℝ) :
    ∃ i : ℕ, i ≤ N ∧ freeStartMax p q hm N ω = freeScore p q hm (translate (i, 0) ω) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin (N + 1) ↦ freeScore p q hm (translate (i.val, 0) ω))
  exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hi⟩

theorem freeScore_le_freeStartMax (p q : ℝ) (hm : 0 < m) (hi : i ≤ N) (ω : Site → ℝ) :
    freeScore p q hm (translate (i, 0) ω) ≤ freeStartMax p q hm N ω := by
  have h : ∀ j : Fin (N + 1), freeScore p q hm (translate (j.val, 0) ω) ≤
      freeStartMax p q hm N ω := by
    simpa only [freeStartMax, Finset.sup'_le_iff, Finset.mem_univ, forall_const] using
      (show freeStartMax p q hm N ω ≤ freeStartMax p q hm N ω from le_rfl)
  exact h ⟨i, Nat.lt_succ_of_le hi⟩

theorem measurable_freeStartMax (p q : ℝ) (hm : 0 < m) (N : ℕ) :
    Measurable (freeStartMax p q hm N) := by
  apply measurable_of_Iic
  intro b
  have he : {ω | freeStartMax p q hm N ω ≤ b} =
      ⋂ i : Fin (N + 1), {ω | freeScore p q hm (translate (i.val, 0) ω) ≤ b} := by
    ext ω
    simp [freeStartMax, Finset.sup'_le_iff]
  change MeasurableSet {ω | freeStartMax p q hm N ω ≤ b}
  rw [he]
  refine MeasurableSet.iInter fun i ↦ measurableSet_le
    ((measurable_freeScore _ _ _).comp ?_) measurable_const
  unfold translate
  fun_prop

private theorem endpoint_reverse_le (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (i : ℕ) :
    endpointValue ω p q hm (Int.natCast_nonneg i) ≤
      endpointValue (halfTurn (i, m - 1) ω) p q hm (Int.natCast_nonneg i) := by
  let t : Site := (i, m - 1)
  have h : (0 : Site) ≤ t := ⟨Int.natCast_nonneg _, by change 0 ≤ m - 1; omega⟩
  obtain ⟨b, hb⟩ := exists_optimal_piece ω p q h
  obtain ⟨c, hc⟩ := reverse_rowScore t ω p q b
  have hv (x z : Site) (a : Path x z) (hx : x = 0) (hz : z = t) :
      a.rowScore (halfTurn t ω) p q ≤ rowValue (halfTurn t ω) p q h := by
    subst x z
    exact a.rowScore_le ..
  exact (hb.ge.trans hc.ge).trans (hv _ _ c (sub_self _) (sub_zero _))

theorem endpoint_halfTurn (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (y i : ℕ) :
    endpointValue (halfTurn (y, m - 1) ω) p q hm (Int.natCast_nonneg i) =
      endpointValue (translate ((y : ℤ) - i, 0) ω) p q hm (Int.natCast_nonneg i) := by
  have he : halfTurn (i, m - 1) (translate ((y : ℤ) - i, 0) ω) = halfTurn (y, m - 1) ω := by
    funext x
    dsimp only [halfTurn, translate]
    apply congrArg ω
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega
  rw [← he]
  refine le_antisymm ?_ (endpoint_reverse_le _ _ _ _ _)
  have hrev (t : Site) (η : Site → ℝ) : halfTurn t (halfTurn t η) = η := by
    funext x
    simp [halfTurn]
  simpa only [hrev] using endpoint_reverse_le
    (halfTurn (i, m - 1) (translate ((y : ℤ) - i, 0) ω)) p q hm i

/-- General crossing bound. Each side is inclusive, so either path may
itself terminate at the prescribed column. -/
theorem localized_crossing (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hm : 0 < m)
    {S T : Set ℕ} (hS : ∀ i ∈ S, i ≤ y ∧ y - i ≤ N) (hT : ∀ j ∈ T, y ≤ j)
    (hl : 1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hm S a))
    (hr : 1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hm T a)) :
    1 / 16 ≤ (iid μ).real {ω | 2 * a ≤ endpointValue ω p (price μ p) hm
      (Int.natCast_nonneg y) + freeStartMax p (price μ p) hm N ω} := by
  let q := price μ p
  let t : Site := (y, m-1)
  let A := reachesScore p q hm T a
  let B := halfTurn t ⁻¹' reachesScore p q hm S a
  have ht := iid_halfTurn μ t
  have hb : IsUpperSet B := by
    intro ω η h hω
    have he : halfTurn t ω ≤ halfTurn t η := fun x ↦ h (t-x)
    exact isUpperSet_reachesScore _ _ _ _ _ he hω
  have hmB : MeasurableSet B := (measurableSet_reachesScore _ _ _ _ _).preimage ht.measurable
  have hB : 1 / 4 ≤ (iid μ).real B := by
    rw [show B = halfTurn t ⁻¹' reachesScore p q hm S a from rfl,
      ht.measureReal_preimage (measurableSet_reachesScore ..).nullMeasurableSet]
    exact hl
  have hab : (iid μ).real A * (iid μ).real B ≤ (iid μ).real (A ∩ B) :=
    AhlbergHoffman.Strict.Percolation.infinitePi_harris (X := fun _ : Site ↦ ℝ)
      (fun _ ↦ μ) (isUpperSet_reachesScore ..) hb (measurableSet_reachesScore ..) hmB
  have hlow : 1 / 16 ≤ (iid μ).real (A ∩ B) := by
    exact (show (1:ℝ)/16 = 1/4 * (1/4) by norm_num).trans_le
      ((mul_le_mul hr hB (by norm_num) measureReal_nonneg).trans hab)
  have hu : ∀ᵐ ω ∂iid μ, ∀ x : ℤ,
      freeValue (translate (x, 0) ω) p q hm = ↑(freeScore p q hm (translate (x, 0) ω)) :=
    ae_all_iff.mpr fun x ↦
      (iid_translate μ (x, 0)).quasiMeasurePreserving.ae (freeScore_spec hμ hp hm).1
  refine hlow.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hu] with ω hω
  rintro ⟨⟨j, hj, hr'⟩, i, hi, hl'⟩
  obtain ⟨hiy, hn⟩ := hS i hi
  change a ≤ endpointValue (halfTurn (y, m-1) ω) p q hm (Int.natCast_nonneg i) at hl'
  rw [endpoint_halfTurn] at hl'
  have hcross := crossing_free_bound ω p q hm (Or.inl ⟨hiy, hT j hj⟩) (hω _)
  have hfree := freeScore_le_freeStartMax p q hm hn ω
  rw [Nat.cast_sub hiy] at hfree
  change 2 * a ≤ _
  rw [two_mul]
  exact ((add_le_add hr' hl').trans hcross).trans (add_le_add le_rfl hfree)

end LPP.LowerTail
