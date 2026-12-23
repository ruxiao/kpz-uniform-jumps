module

public import LPP.Stationary.Origins
import Mathlib.Tactic.Linarith

/-!
# The finite-depth profile is an attained row output, pp. 31–34

A geodesic to the initial row splits at its first entrance into any
intermediate row. The contribution before this entrance is a path in
the new rows and the remainder is bounded by the earlier profile.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {ω : Environment} {p q : ℝ} {x y : Site} {r : ℤ}

private theorem Optimal.path_prefix_le (ho : Optimal p q ω) (a : Path x y)
    (hy : y.2 < 0) :
    a.departure ω + ω y + profile p q ω (north y) ≤ profile p q ω x := by
  induction a with
  | nil x =>
    rw [Path.departure_nil, zero_add]
    exact ho.child_le hy (Or.inr rfl)
  | @cons x z y e a ih =>
    have hx : x.2 < 0 := (e.le.2.trans a.le.2).trans_lt hy
    rw [Path.departure_cons, add_assoc (ω x), add_assoc (ω x)]
    exact (add_le_add le_rfl (ih hy)).trans (ho.child_le hx e)

/-- The contribution of an arbitrary candidate below row `r` is bounded
by the full profile after including the boundary value at row `r`. -/
theorem Optimal.prefix_le (ho : Optimal p q ω) (h : x ≤ y) (hy : y.2 < 0) :
    passage ω h + ω y + profile p q ω (north y) ≤ profile p q ω x := by
  obtain ⟨a, ha⟩ := exists_geodesic ω h
  rw [← ha]
  exact ho.path_prefix_le a hy

private theorem Optimal.split_prefix (ho : Optimal p q ω) (a : Path x y)
    (hy : y.2 = -1) (hx : x.2 < r) (hr : r ≤ 0) :
    ∃ (z : Site) (_ : z.2 + 1 = r) (b : Path x z),
      a.departure ω + ω y - p * y.1 ≤
        b.departure ω + ω z + profile p q ω (north z) := by
  induction a with
  | nil x =>
    have he : x.2 + 1 = r := by omega
    refine ⟨x, he, Path.nil _, ?_⟩
    rw [profile_boundary _ _ _ (by simp [north, hy])]
    simp only [north, neg_mul, sub_eq_add_neg, le_refl]
  | @cons x z y e a ih =>
    by_cases hzr : z.2 < r
    · obtain ⟨w, hw, b, hb⟩ := ih hy hzr
      refine ⟨w, hw, Path.cons e b, ?_⟩
      rw [Path.departure_cons, Path.departure_cons]
      linarith only [hb]
    rw [Path.departure_cons]
    rcases e with rfl | rfl
    · exact (hzr hx).elim
    have hrow : x.2 + 1 = r := by simp only [north] at hzr; omega
    have hn : (north x).2 < 0 := a.le.2.trans_lt (by omega)
    have h := (ho _ hn).1 y hy a.le
    unfold payoff at h
    refine ⟨x, hrow, Path.nil _, ?_⟩
    rw [Path.departure_nil]
    linarith only [a.departure_le ω, h]

theorem Optimal.exists_prefix (ho : Optimal p q ω) (hx : x.2 < r) (hr : r ≤ 0) :
    ∃ (k : ℤ) (h : x ≤ ((k, r - 1) : Site)),
      profile p q ω x = passage ω h + ω (k, r - 1) + profile p q ω (k, r) := by
  obtain ⟨y, hy, h, he⟩ := (ho x (hx.trans_le hr)).2
  obtain ⟨a, ha⟩ := exists_geodesic ω h
  obtain ⟨⟨k, l⟩, hl, b, hb⟩ := ho.split_prefix a hy hx hr
  have hle : l = r - 1 := by simp only at hl; omega
  subst l
  simp only [north, sub_add_cancel] at hb
  refine ⟨k, b.le, le_antisymm ?_ ?_⟩
  · rw [he, payoff, ← ha]
    exact hb.trans (add_le_add (add_le_add (b.departure_le ω) le_rfl) le_rfl)
  · simpa only [north, sub_add_cancel] using ho.prefix_le b.le (by dsimp; omega)

private theorem originValue_translate {s : ℕ} {i k : ℤ} (hs : 0 < s) (hik : i ≤ k) :
    originValue (translate (0, r) ω) hs hik =
      passage ω (x := (i, r - s)) (y := (k, r - 1)) ⟨hik, by dsimp; omega⟩ +
        ω (k, r - 1) := by
  simp [originValue, passage_translate, translate, Prod.mk_add_mk, sub_eq_add_neg, add_comm r]

/-- The actual earlier profile can serve as the input at every cut row.
Both sides use the same sampled environment. -/
theorem Optimal.output (ho : Optimal p q ω) (hr : r ≤ 0) (s : ℕ) (i : ℤ) :
    IsOutput (translate (0, r) ω) (fun k ↦ profile p q ω (k, r)) s i
      (profile p q ω (i, r - s)) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp
  refine (isOutput_pos hs).mpr ⟨fun k hik ↦ ?_, ?_⟩
  · rw [originValue_translate]
    have h : ((i, r - s) : Site) ≤ (k, r - 1) := ⟨hik, by dsimp; omega⟩
    simpa only [north, sub_add_cancel] using ho.prefix_le h (by dsimp; omega)
  · obtain ⟨k, h, hk⟩ := ho.exists_prefix (x := (i, r - s)) (by dsimp; omega) hr
    exact ⟨k, h.1, by rw [originValue_translate]; exact hk⟩

/-- At time zero the boundary is the deterministic affine input. -/
theorem Optimal.affine_output (ho : Optimal p q ω) (s : ℕ) (i : ℤ) :
    IsOutput ω (fun k ↦ -p * k) s i (profile p q ω (i, -(s : ℤ))) := by
  have ht : translate (0, 0) ω = ω := by
    funext z
    change ω (z + 0) = ω z
    rw [add_zero]
  have he (k : ℤ) : profile p q ω (k, 0) = -p * k := profile_boundary _ _ _ le_rfl
  simpa only [ht, he, zero_sub] using ho.output (r := 0) le_rfl s i

/-- One event for all cut rows, lengths and output columns. -/
theorem ae_profile_output {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, ∀ r : ℤ, r ≤ 0 → ∀ (s : ℕ) (i : ℤ),
      IsOutput (translate (0, r) ω) (fun k ↦ profile p (Shape.price μ p) ω (k, r)) s i
        (profile p (Shape.price μ p) ω (i, r - s)) :=
  (ae_optimal hμ hp).mono fun _ ho _ hr ↦ ho.output hr

end LPP.Stationary

