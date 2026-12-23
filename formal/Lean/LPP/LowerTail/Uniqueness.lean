module

public import LPP.LowerTail.Resample
public import LPP.Paths.Influence
public import LPP.Paths.Rows
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of passage paths and row pieces, p. 36

Proved. At the first step where two paths differ, the next vertex of one
path is absent from the other. Resampling this weight rules out equality
of the two scores. We take the countable intersection over all lattice paths
after fixing the prices.
-/

@[expose] public section

open MeasureTheory

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y z w : Site}

private noncomputable def full (a : Path x y) (ω : Site → ℝ) : ℝ :=
  a.departure ω + ω y

private theorem measurable_full (a : Path x y) : Measurable (full a) :=
  a.measurable_departure.add (measurable_pi_apply _)

private theorem full_cons (e : Step x z) (a : Path z y) (ω : Site → ℝ) :
    full (.cons e a) ω = ω x + full a ω := by
  simp [full, add_assoc]

private theorem full_resample (a : Path x y) (u : (Site → ℝ) × ℝ) :
    full a (resample x u) = full a u.1 + (u.2 - u.1 x) := by
  have he : a.arrival (resample x u) = a.arrival u.1 := by
    have hoff (v : Site) (hv : x < v) : resample x u v = u.1 v :=
      Function.update_of_ne hv.ne' _ _
    exact le_antisymm (a.arrival_mono_on fun v hv _ => (hoff v hv).le)
      (a.arrival_mono_on fun v hv _ => (hoff v hv).ge)
  rw [a.arrival_eq_departure, a.arrival_eq_departure,
    show resample x u x = u.2 from Function.update_self _ _ _] at he
  unfold full
  linarith only [he]

private theorem full_resample_of_not_le (a : Path z w) (h : ¬z ≤ x)
    (u : (Site → ℝ) × ℝ) : full a (resample x u) = full a u.1 := by
  have hoff (v : Site) (hv : z ≤ v) : resample x u v = u.1 v :=
    Function.update_of_ne (show v ≠ x by rintro rfl; contradiction) _ _
  have he : a.departure (resample x u) = a.departure u.1 :=
    le_antisymm (a.departure_mono_on fun v hv _ => (hoff v hv).le)
      (a.departure_mono_on fun v hv _ => (hoff v hv).ge)
  rw [full, he, hoff w a.le, full]

private theorem full_ne (hμ : ConditionB μ) (a : Path x y) (c : ℝ) :
    ∀ᵐ ω ∂iid μ, full a ω ≠ c :=
  ae_ne_of_resample x (.of_forall (full_resample a)) hμ (measurable_full a).aemeasurable c

private theorem full_diff_ne (hμ : ConditionB μ) (a : Path x y) (b : Path z w)
    (h : ¬z ≤ x) (c : ℝ) : ∀ᵐ ω ∂iid μ, full a ω - full b ω ≠ c := by
  apply ae_ne_of_resample x _ hμ ((measurable_full a).sub (measurable_full b)).aemeasurable
  filter_upwards with u
  simp only [Pi.sub_apply]
  rw [full_resample a, full_resample_of_not_le b h]
  ring

private theorem next_not_le {u v : Site} (e : Step x u) (f : Step x v)
    (hne : u ≠ v) : ¬v ≤ u := by
  intro h
  have h₁ := h.1
  have h₂ := h.2
  have he : layer u = layer v := e.layer_eq.trans f.layer_eq.symm
  unfold layer at he
  exact hne (Prod.ext (by omega) (by omega))

private theorem full_tie (hμ : ConditionB μ) (a : Path x y) (b : Path x z) (c : ℝ) :
    ∀ᵐ ω ∂iid μ, full a ω - full b ω = c →
      (⟨y,a⟩ : Σ t, Path x t) = ⟨z,b⟩ := by
  induction a generalizing z with
  | nil x =>
    cases b with
    | nil => exact .of_forall fun _ _ => rfl
    | cons f b =>
      filter_upwards [full_ne hμ b (-c)] with ω hω
      intro he
      rw [full_cons, show full (.nil x) ω = ω x by simp [full]] at he
      exact (hω (by linarith)).elim
  | @cons x u y e a ih =>
    cases b with
    | nil =>
      filter_upwards [full_ne hμ a c] with ω hω
      intro he
      rw [full_cons, show full (.nil x) ω = ω x by simp [full]] at he
      exact (hω (by linarith)).elim
    | @cons _ v z f b =>
      by_cases huv : u = v
      · subst v
        filter_upwards [ih b] with ω hω
        intro he
        rw [full_cons, full_cons, add_sub_add_left_eq_sub] at he
        have ht := hω he
        cases ht
        rfl
      · filter_upwards [full_diff_ne hμ a b (next_not_le e f huv) c] with ω hω
        intro he
        rw [full_cons, full_cons, add_sub_add_left_eq_sub] at he
        exact (hω he).elim

/-- Proved. On one event all row paths starting at the same site have
distinct scores, even for differing terminals. The price pair is fixed. -/
theorem ae_rowScore_injective (hμ : ConditionB μ) (p q : ℝ) :
    ∀ᵐ ω ∂iid μ, ∀ (x y z : Site) (a : Path x y) (b : Path x z),
      a.rowScore ω p q = b.rowScore ω p q →
      (⟨y,a⟩ : Σ t, Path x t) = ⟨z,b⟩ := by
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ae_all_iff.mpr fun z =>
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
  filter_upwards [full_tie hμ a b (p * ((y.1 : ℝ) - z.1) + q * ((y.2 : ℝ) - z.2))]
    with ω hω
  intro he
  apply hω
  unfold Path.rowScore at he
  unfold full
  linarith

/-- Proved. All reachable pairs have a unique optimal path simultaneously.
The conclusion also covers zero steps. -/
theorem ae_unique_geodesic (hμ : ConditionB μ) :
    ∀ᵐ ω ∂iid μ, ∀ (x y : Site), x ≤ y → ∃! a : Path x y, a.IsGeodesic ω := by
  filter_upwards [ae_rowScore_injective hμ 0 0] with ω hω
  intro x y h
  obtain ⟨a,ha⟩ := exists_geodesic ω h
  refine ⟨a,ha,?_⟩
  intro b hb
  have he : b.rowScore ω 0 0 = a.rowScore ω 0 0 := by
    rw [Path.rowScore, Path.rowScore, ha, show b.departure ω = passage ω h from hb]
  exact eq_of_heq (Sigma.mk.inj (hω x y y b a he)).2

/-- Proved. All reachable fixed terminals have unique maximizing row pieces
simultaneously, and the event can be chosen independently of the prices. -/
theorem ae_unique_row_piece (hμ : ConditionB μ) :
    ∀ᵐ ω ∂iid μ, ∀ (p q : ℝ) (x y : Site) (h : x ≤ y),
      ∃! a : Path x y, a.rowScore ω p q = rowValue ω p q h := by
  filter_upwards [ae_unique_geodesic hμ] with ω hω
  intro p q x y h
  obtain ⟨a,ha,huniq⟩ := hω x y h
  refine ⟨a,?_,?_⟩
  · change a.rowScore ω p q = rowValue ω p q h
    rw [Path.rowScore, rowValue, show a.departure ω = passage ω h from ha]
  · intro b hb
    apply huniq
    simpa [Path.IsGeodesic, Path.rowScore, rowValue] using hb

/-- Proved. For fixed prices the optimal scores for distinct terminals
cannot tie. In particular each attained free maximum has a unique terminal. -/
theorem ae_rowValue_injective (hμ : ConditionB μ) (p q : ℝ) :
    ∀ᵐ ω ∂iid μ, ∀ (x y z : Site) (h : x ≤ y) (k : x ≤ z),
      rowValue ω p q h = rowValue ω p q k → y = z := by
  filter_upwards [ae_rowScore_injective hμ p q] with ω hω
  intro x y z h k he
  obtain ⟨a,ha⟩ := exists_optimal_piece ω p q h
  obtain ⟨b,hb⟩ := exists_optimal_piece ω p q k
  exact (Sigma.mk.inj (hω x y z a b (ha.trans (he.trans hb.symm)))).1

/-- Proved. At fixed prices, every attained score level has a unique terminal
and a unique maximizing path there. The score level may depend on the field. -/
theorem ae_unique_at_level (hμ : ConditionB μ) (p q : ℝ) :
    ∀ᵐ ω ∂iid μ, ∀ (x : Site) (r : ℝ), (∃ y : Site, ∃ h : x ≤ y, rowValue ω p q h = r) →
      ∃! a : Σ y, Path x y, a.2.rowScore ω p q = r := by
  filter_upwards [ae_rowScore_injective hμ p q] with ω hω
  rintro x r ⟨y,h,he⟩
  obtain ⟨a,ha⟩ := exists_optimal_piece ω p q h
  refine ⟨⟨y,a⟩,ha.trans he,?_⟩
  rintro ⟨z,b⟩ hb
  exact hω x z y b a (hb.trans (ha.trans he).symm)

end LPP.LowerTail
