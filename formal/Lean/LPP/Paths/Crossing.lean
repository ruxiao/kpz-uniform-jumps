module

public import LPP.Paths.Basic
import Mathlib.Tactic.Linarith

/-!
# Crossing paths and the four-point inequality

The northwest order works both along rows and along layers. Thus a single
intersection argument covers the exchange on p. 37 and formula (7.13) on p. 96.
All the statements here allow ties.
-/

@[expose] public section

namespace LPP

variable {x y z w u v : Site}

def Northwest (x z : Site) : Prop := x.1 ≤ z.1 ∧ z.2 ≤ x.2

theorem northwest_site_iff {i j s : ℤ} : Northwest (site i s) (site j s) ↔ i ≤ j := by
  simp only [Northwest, site]
  omega

theorem Northwest.uncross (a : Northwest x z) (b : Northwest w y) (h : x ≤ y) (k : z ≤ w) :
    x ≤ w ∧ z ≤ y :=
  ⟨⟨a.1.trans k.1, h.2.trans b.2⟩, ⟨k.1.trans b.1, a.2.trans h.2⟩⟩

theorem Step.fst_le (e : Step x y) : y.1 ≤ x.1 + 1 := by
  rcases e with rfl | rfl <;> simp [east, north]

theorem Step.snd_le (e : Step x y) : y.2 ≤ x.2 + 1 := by
  rcases e with rfl | rfl <;> simp [east, north]

namespace Path

/-- A visit includes the possibility of meeting at either endpoint. -/
def Visits (p : Path x y) (v : Site) : Prop :=
  ∃ (a : Path x v) (b : Path v y), p = a.append b

theorem visits_start (p : Path x y) : p.Visits x := ⟨nil x, p, rfl⟩

theorem visits_end (p : Path x y) : p.Visits y := ⟨p, nil y, p.append_nil.symm⟩

theorem Visits.cons {p : Path u y} (h : p.Visits v) (e : Step x u) :
    (Path.cons e p).Visits v := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨Path.cons e a, b, rfl⟩

/-- Advance the left path while its column is strictly smaller. When the columns
agree, advance the lower path. The two weak inequalities persist until a meeting. -/
private theorem meet_of_bound (n : ℕ) (p : Path x y) (q : Path z w)
    (hn : p.length + q.length < n) (a : Northwest x z) (b : Northwest w y) :
    ∃ v, p.Visits v ∧ q.Visits v := by
  induction n generalizing x y z w with
  | zero => omega
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := a
    by_cases hx : x.1 < z.1
    · cases p with
      | nil => exact False.elim (hx.not_ge (q.le.1.trans b.1))
      | cons e p =>
        have h := e.fst_le
        obtain ⟨v, hp, hq⟩ := ih p q (by rw [length] at hn; omega)
          ⟨by omega, h₂.trans e.le.2⟩ b
        exact ⟨v, hp.cons e, hq⟩
    · by_cases hy : z.2 < x.2
      · cases q with
        | nil => exact False.elim (hy.not_ge (p.le.2.trans b.2))
        | cons e q =>
          have h := e.snd_le
          obtain ⟨v, hp, hq⟩ := ih p q (by rw [length] at hn; omega)
            ⟨h₁.trans e.le.1, by omega⟩ b
          exact ⟨v, hp, hq.cons e⟩
      · have hxz : x = z := Prod.ext (by omega) (by omega)
        subst z
        exact ⟨x, p.visits_start, q.visits_start⟩

theorem meet (p : Path x y) (q : Path z w) (a : Northwest x z) (b : Northwest w y) :
    ∃ v, p.Visits v ∧ q.Visits v :=
  meet_of_bound (p.length + q.length + 1) p q (Nat.lt_succ_self _) a b

/-- The exchanged paths preserve the total for every weight field simultaneously. -/
theorem exchange_tails {p : Path x y} {q : Path z w} (hp : p.Visits v) (hq : q.Visits v) :
    ∃ (p' : Path x w) (q' : Path z y), ∀ ω : Site → ℝ,
      p'.departure ω + q'.departure ω = p.departure ω + q.departure ω ∧
      p'.arrival ω + q'.arrival ω = p.arrival ω + q.arrival ω := by
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨c, d, rfl⟩ := hq
  refine ⟨a.append d, c.append b, fun ω => ?_⟩
  simp only [departure_append, arrival_append]
  constructor <;> ac_rfl

end Path

variable (ω : Site → ℝ)

/-- Equality in concatenation holds exactly when some geodesic visits the join. -/
theorem passage_eq_iff_exists_geodesic_visits (h : x ≤ v) (k : v ≤ y) :
    passage ω h + passage ω k = passage ω (h.trans k) ↔
      ∃ p : Path x y, p.IsGeodesic ω ∧ p.Visits v := by
  constructor
  · intro he
    obtain ⟨a, ha⟩ := exists_geodesic ω h
    obtain ⟨b, hb⟩ := exists_geodesic ω k
    refine ⟨a.append b, ?_, a, b, rfl⟩
    unfold Path.IsGeodesic
    rw [Path.departure_append, ha, hb]
    exact he
  · rintro ⟨p, hp, a, b, rfl⟩
    refine le_antisymm (passage_superadditive ω h k) ?_
    unfold Path.IsGeodesic at hp
    rw [← hp, Path.departure_append]
    exact add_le_add (a.departure_le ω) (b.departure_le ω)

theorem passage_four_point (a : Northwest x z) (b : Northwest w y) (h : x ≤ y) (k : z ≤ w) :
    passage ω h + passage ω k ≤
      passage ω (a.uncross b h k).1 + passage ω (a.uncross b h k).2 := by
  obtain ⟨p, hp⟩ := exists_geodesic ω h
  obtain ⟨q, hq⟩ := exists_geodesic ω k
  obtain ⟨_, hv, hu⟩ := p.meet q a b
  obtain ⟨p', q', he⟩ := Path.exchange_tails hv hu
  rw [← hp, ← hq, ← (he ω).1]
  exact add_le_add (p'.departure_le ω) (q'.departure_le ω)

theorem arrival_four_point (a : Northwest x z) (b : Northwest w y) (h : x ≤ y) (k : z ≤ w) :
    arrival ω h + arrival ω k ≤
      arrival ω (a.uncross b h k).1 + arrival ω (a.uncross b h k).2 := by
  simp only [arrival_eq_passage]
  linarith only [passage_four_point ω a b h k]

/-- Strict inequality forces disjointness of *every* pair of geodesics on the larger side. -/
theorem geodesics_disjoint_of_strict {p : Path x y} {q : Path z w}
    (hp : p.IsGeodesic ω) (hq : q.IsGeodesic ω) (h : x ≤ w) (k : z ≤ y)
    (hlt : passage ω h + passage ω k < passage ω p.le + passage ω q.le) :
    ¬ ∃ v, p.Visits v ∧ q.Visits v := by
  rintro ⟨v, hv, hu⟩
  obtain ⟨p', q', he⟩ := Path.exchange_tails hv hu
  apply hlt.not_ge
  rw [← (show p.departure ω = _ from hp), ← (show q.departure ω = _ from hq), ← (he ω).1]
  exact add_le_add (p'.departure_le ω) (q'.departure_le ω)

variable {s t i i' j j' : ℤ}

theorem Communicate.uncross (h : Communicate s t i j') (k : Communicate s t i' j)
    (hi : i ≤ i') (hj : j ≤ j') : Communicate s t i j ∧ Communicate s t i' j' := by
  unfold Communicate at *
  omega

/-- The centered arrival kernel of §7, p. 87. -/
noncomputable def kernel (d b : ℝ) (h : Communicate s t i j) : ℝ :=
  arrival ω (site_le_site_iff.mpr h) - d * ((j : ℝ) - i) - b * ((t : ℝ) - s)

/-- Formula (7.13). Reachability of the two crossing pairs suffices. -/
theorem kernel_four_point (d b : ℝ) (hi : i ≤ i') (hj : j ≤ j')
    (h : Communicate s t i j') (k : Communicate s t i' j) :
    kernel ω d b h + kernel ω d b k ≤
      kernel ω d b (h.uncross k hi hj).1 + kernel ω d b (h.uncross k hi hj).2 := by
  unfold kernel
  have hm := arrival_four_point ω (northwest_site_iff.mpr hi) (northwest_site_iff.mpr hj)
    (site_le_site_iff.mpr h) (site_le_site_iff.mpr k)
  linarith only [hm]

end LPP
