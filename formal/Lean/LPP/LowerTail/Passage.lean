module

public import LPP.LowerTail.Exponential
public import LPP.Paths.Rows
import Mathlib.Probability.Independence.InfinitePi

/-!
# CDF log-concavity for lattice passage times and row scores

We apply the finite affine maximum assertion of Lemma 3.2, pp. 37–38.
All vertices used by the paths lie in one finite rectangle. For the row
score (3.3) the final vertex contributes one additional weight, including
when the piece consists of a single vertex.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LPP

variable {x y z : Site}

/-- Count the departures from a specified vertex. -/
def Path.departureCount (v : Site) : {x y : Site} → Path x y → ℕ
  | _, _, .nil _ => 0
  | x, _, .cons _ p => (if v = x then 1 else 0) + p.departureCount v

theorem Path.departure_eq_sum (p : Path x y) (ω : Site → ℝ) (S : Finset Site)
    (hS : ∀ v, x ≤ v → v ≤ y → v ∈ S) :
    p.departure ω = ∑ v ∈ S, (p.departureCount v : ℝ) * ω v := by
  induction p with
  | nil => simp [Path.departureCount]
  | @cons x z y e p ih =>
    have hx := hS x le_rfl (e.le.trans p.le)
    rw [Path.departure_cons, ih (fun v hl hu => hS v (e.le.trans hl) hu)]
    simp [Path.departureCount, Nat.cast_ite, add_mul, Finset.sum_add_distrib, ite_mul, hx]

namespace LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Enumerate a finite set of sites once, so the coordinate weights are independent
even when many paths use the same vertex. -/
private theorem cdf_of_site_max
    (hlaw : ConditionB μ ∨ ∃ r : ℝ, 0 < r ∧ μ = expMeasure r)
    {ι : Type*} [Finite ι] [Nonempty ι] (S : Finset Site)
    (a : ι → Site → ℝ) (ha : ∀ j v, 0 ≤ a j v) (b : ι → ℝ)
    (X : (Site → ℝ) → ℝ)
    (hX : ∀ ω r, X ω ≤ r ↔ ∀ j, b j + ∑ v ∈ S, a j v * ω v ≤ r) :
    CDFLogConcave (iid μ) X := by
  let := Fintype.ofFinite ι
  let n := Fintype.card ↥S
  let e : Fin n ≃ ↥S := (Fintype.equivFin ↥S).symm
  let W (i : Fin n) (ω : Site → ℝ) := ω (e i)
  have hm (i : Fin n) : AEMeasurable (W i) (iid μ) := (measurable_pi_apply _).aemeasurable
  have hi : iIndepFun W (iid μ) := by
    have h : iIndepFun (fun v : Site => fun ω : Site → ℝ => ω v) (iid μ) :=
      iIndepFun_infinitePi (P := fun _ : Site => μ) (X := fun _ => id) (fun _ => measurable_id)
    exact h.precomp (g := fun i => (e i : Site)) (Subtype.val_injective.comp e.injective)
  have hmap (i : Fin n) : (iid μ).map (W i) = μ :=
    Measure.infinitePi_map_eval (fun _ : Site => μ) (e i)
  let A (j : ι) (i : Fin n) := a j (e i)
  have hA (j i) : 0 ≤ A j i := ha j (e i)
  have he : X = fun ω => affineMax A b (fun i => W i ω) := by
    funext ω
    apply eq_of_forall_ge_iff
    intro r
    rw [hX, affineMax_le_iff]
    apply forall_congr'
    intro j
    have hs : ∑ i, A j i * W i ω = ∑ v ∈ S, a j v * ω v :=
      (e.sum_comp (fun v : S => a j v * ω v)).trans (S.sum_attach (fun v => a j v * ω v))
    rw [hs]
  rw [he]
  rcases hlaw with hB | ⟨r, hr, hμ⟩
  · refine affineMax_cdf_logConcave_of_conditionB hm hi (fun i => ?_) hA b
    have aux (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = μ) : ConditionB ν := by
      subst ν
      exact hB
    exact aux _ (hmap i)
  · exact affineMax_cdf_logConcave_of_exponential hm hi (rate := fun _ => r)
      (fun _ => hr) (fun i => (hmap i).trans hμ) hA b

/-- A finite family of terminals in the rectangle `[x,z]`. Each path pays a
departure weight at every step, a nonnegative multiple of the final weight,
and a deterministic offset depending on its terminal. -/
theorem cdf_of_terminal_max
    (hlaw : ConditionB μ ∨ ∃ r : ℝ, 0 < r ∧ μ = expMeasure r)
    {ι : Type*} [Finite ι] [Nonempty ι] (y : ι → Site)
    (h : ∀ i, x ≤ y i) (hz : ∀ i, y i ≤ z) {c : ℝ} (hc : 0 ≤ c)
    (b : ι → ℝ) (X : (Site → ℝ) → ℝ)
    (hX : ∀ ω r, X ω ≤ r ↔ ∀ i, passage ω (h i) + c * ω (y i) + b i ≤ r) :
    CDFLogConcave (iid μ) X := by
  let S := Finset.Icc x z
  let J := Σ i, Path x (y i)
  have : Nonempty J := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨p⟩ := Path.nonempty_iff.mpr (h i)
    exact ⟨⟨i, p⟩⟩
  let a (j : J) (v : Site) := (j.2.departureCount v : ℝ) + if v = y j.1 then c else 0
  have ha (j : J) (v : Site) : 0 ≤ a j v :=
    add_nonneg (Nat.cast_nonneg _) (by split <;> first | exact hc | exact le_rfl)
  have he (j : J) (ω : Site → ℝ) :
      b j.1 + ∑ v ∈ S, a j v * ω v = j.2.departure ω + c * ω (y j.1) + b j.1 := by
    have hy : y j.1 ∈ S := Finset.mem_Icc.mpr ⟨h j.1, hz j.1⟩
    rw [j.2.departure_eq_sum ω S (fun v hl hu => Finset.mem_Icc.mpr ⟨hl, hu.trans (hz j.1)⟩)]
    simp only [a, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left hy]
    exact add_comm _ _
  apply cdf_of_site_max hlaw S a ha (fun j => b j.1) X
  intro ω r
  rw [hX]
  constructor
  · intro hr j
    rw [he]
    exact (add_le_add (add_le_add (j.2.departure_le ω) le_rfl) le_rfl).trans (hr j.1)
  · intro hr i
    obtain ⟨p, hp⟩ := exists_geodesic ω (h i)
    have he' := hr ⟨i, p⟩
    rw [he] at he'
    rw [← hp]
    exact he'

private theorem cdf_of_fixed_terminal
    (hlaw : ConditionB μ ∨ ∃ r : ℝ, 0 < r ∧ μ = expMeasure r)
    (h : x ≤ y) {c : ℝ} (hc : 0 ≤ c) (b : ℝ) :
    CDFLogConcave (iid μ) (fun ω => passage ω h + c * ω y + b) :=
  cdf_of_terminal_max hlaw (ι := Unit) (z := y) (fun _ => y)
    (fun _ => h) (fun _ => le_rfl) hc (fun _ => b) _ (fun _ _ => by simp)

private theorem cdf_of_row
    (hlaw : ConditionB μ ∨ ∃ r : ℝ, 0 < r ∧ μ = expMeasure r)
    (p q : ℝ) (h : x ≤ y) :
    CDFLogConcave (iid μ) (fun ω => rowValue ω p q h) := by
  simpa only [rowValue, one_mul, sub_eq_add_neg, add_assoc] using
    cdf_of_fixed_terminal hlaw h zero_le_one
      (-(p * ((y.1 : ℝ) - x.1)) - q * ((y.2 : ℝ) + 1 - x.2))

theorem passage_cdf_logConcave (hμ : ConditionB μ) (h : x ≤ y) :
    CDFLogConcave (iid μ) (fun ω => passage ω h) := by
  simpa using cdf_of_fixed_terminal (Or.inl hμ) h (le_refl 0) 0

theorem rowValue_cdf_logConcave (hμ : ConditionB μ) (p q : ℝ) (h : x ≤ y) :
    CDFLogConcave (iid μ) (fun ω => rowValue ω p q h) :=
  cdf_of_row (Or.inl hμ) p q h

/-- The CDF assertion of Lemma 3.2 for `Rᵐᵢ(j)`, with `p` and `q = q(p)`
allowed to be arbitrary deterministic centering coefficients. -/
theorem endpointValue_cdf_logConcave (hμ : ConditionB μ) (p q : ℝ) {m i j : ℤ}
    (hm : 0 < m) (h : i ≤ j) :
    CDFLogConcave (iid μ) (fun ω => endpointValue ω p q hm h) := by
  unfold endpointValue
  exact rowValue_cdf_logConcave hμ p q _

theorem passage_cdf_logConcave_of_exponential {r : ℝ} (hr : 0 < r) (h : x ≤ y) :
    let := isProbabilityMeasure_expMeasure hr
    CDFLogConcave (iid (expMeasure r)) (fun ω => passage ω h) := by
  have := isProbabilityMeasure_expMeasure hr
  simpa using cdf_of_fixed_terminal (μ := expMeasure r) (Or.inr ⟨r, hr, rfl⟩) h (le_refl 0) 0

theorem rowValue_cdf_logConcave_of_exponential {r : ℝ} (hr : 0 < r) (p q : ℝ) (h : x ≤ y) :
    let := isProbabilityMeasure_expMeasure hr
    CDFLogConcave (iid (expMeasure r)) (fun ω => rowValue ω p q h) := by
  have := isProbabilityMeasure_expMeasure hr
  exact cdf_of_row (Or.inr ⟨r, hr, rfl⟩) p q h

theorem endpointValue_cdf_logConcave_of_exponential {r : ℝ} (hr : 0 < r) (p q : ℝ)
    {m i j : ℤ} (hm : 0 < m) (h : i ≤ j) :
    let := isProbabilityMeasure_expMeasure hr
    CDFLogConcave (iid (expMeasure r)) (fun ω => endpointValue ω p q hm h) := by
  unfold endpointValue
  exact rowValue_cdf_logConcave_of_exponential hr p q _

section FreeTerminal

open Filter Topology

variable {m : ℤ}

/-- The maximum over terminal columns `0, …, n` for a piece starting at the origin. -/
noncomputable def windowValue (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (n + 1) => endpointValue ω p q hm (Int.natCast_nonneg i.val))

theorem windowValue_le_iff (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (n : ℕ) (a : ℝ) :
    windowValue ω p q hm n ≤ a ↔
      ∀ i : Fin (n + 1), endpointValue ω p q hm (Int.natCast_nonneg i.val) ≤ a := by
  simp [windowValue, Finset.sup'_le_iff]

theorem measurableSet_windowValue_le (p q : ℝ) (hm : 0 < m) (n : ℕ) (a : ℝ) :
    MeasurableSet {ω | windowValue ω p q hm n ≤ a} := by
  simp only [windowValue_le_iff, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  unfold endpointValue
  exact measurableSet_le
    (measurable_rowValue_of_rows (W := id) p q _ (fun v _ _ => measurable_pi_apply v))
    measurable_const

theorem windowValue_cdf_logConcave
    (hlaw : ConditionB μ ∨ ∃ r : ℝ, 0 < r ∧ μ = expMeasure r)
    (p q : ℝ) (hm : 0 < m) (n : ℕ) :
    CDFLogConcave (iid μ) (fun ω => windowValue ω p q hm n) := by
  let Y (i : Fin (n + 1)) : Site := (i.val, m - 1)
  have h (i : Fin (n + 1)) : ((0, 0) : Site) ≤ Y i :=
    ⟨Int.natCast_nonneg i.val, by change 0 ≤ m - 1; omega⟩
  have hz (i : Fin (n + 1)) : Y i ≤ ((n, m - 1) : Site) :=
    ⟨Int.ofNat_le.mpr (Nat.le_of_lt_succ i.isLt), le_rfl⟩
  let b (i : Fin (n + 1)) := -(p * ((Y i).1 : ℝ)) - q * (((Y i).2 : ℝ) + 1)
  apply cdf_of_terminal_max hlaw Y h hz zero_le_one b
  intro ω r
  rw [windowValue_le_iff]
  simp only [endpointValue, rowValue, b, Y, Int.cast_zero, one_mul, sub_eq_add_neg,
    neg_zero, add_zero, add_assoc]

/-- The supremum defining `Uᵐ₀`. Keeping the value `⊤` permits arbitrary prices
and arbitrary fields. Almost sure finiteness is a separate question on p. 36. -/
noncomputable def freeValue (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) : WithTop ℝ :=
  ⨆ i : ℕ, (endpointValue ω p q hm (Int.natCast_nonneg i) : WithTop ℝ)

theorem freeValue_sublevel (p q : ℝ) (hm : 0 < m) (a : ℝ) :
    {ω | freeValue ω p q hm ≤ (a : WithTop ℝ)} =
      ⋂ n : ℕ, {ω | windowValue ω p q hm n ≤ a} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, freeValue, ciSup_le_iff (OrderTop.bddAbove _),
    WithTop.coe_le_coe, windowValue_le_iff]
  exact ⟨fun h _ i => h i.val, fun h i => h i ⟨i, Nat.lt_succ_self i⟩⟩

/-- The probability of each sublevel of the finite maxima converges even at atoms. -/
theorem tendsto_window_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) (hm : 0 < m) (a : ℝ) :
    Tendsto (fun n => (iid μ).real {ω | windowValue ω p q hm n ≤ a}) atTop
      (𝓝 ((iid μ).real {ω | freeValue ω p q hm ≤ (a : WithTop ℝ)})) := by
  rw [freeValue_sublevel]
  apply (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
  refine tendsto_measure_iInter_atTop
    (fun n => (measurableSet_windowValue_le p q hm n a).nullMeasurableSet) ?_
    ⟨0, measure_ne_top _ _⟩
  intro n k hnk ω hω
  apply (windowValue_le_iff ω p q hm n a).mpr
  intro i
  exact (windowValue_le_iff ω p q hm k a).mp hω ⟨i.val, lt_of_lt_of_le i.isLt
    (Nat.succ_le_succ hnk)⟩

/-- The limiting CDF inequality for the free terminal, p. 38. -/
theorem freeValue_cdf_logConcave
    (hlaw : ConditionB μ ∨ ∃ r : ℝ, 0 < r ∧ μ = expMeasure r)
    (p q : ℝ) (hm : 0 < m) (a b t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (iid μ).real {ω | freeValue ω p q hm ≤ (a : WithTop ℝ)} ^ t *
      (iid μ).real {ω | freeValue ω p q hm ≤ (b : WithTop ℝ)} ^ (1 - t) ≤
      (iid μ).real {ω | freeValue ω p q hm ≤ ↑(t * a + (1 - t) * b)} := by
  have hlim := tendsto_window_cdf μ p q hm
  apply le_of_tendsto_of_tendsto'
    (((hlim a).rpow_const (.inr ht)).mul ((hlim b).rpow_const (.inr (sub_nonneg.mpr ht'))))
    (hlim _)
  exact fun n => windowValue_cdf_logConcave hlaw p q hm n a b t ht ht'

end FreeTerminal

end LowerTail

end LPP
