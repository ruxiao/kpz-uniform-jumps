module

public import LPP.Profile.TranslationBound
import Mathlib.Tactic.Linarith

/-!
# Total variation of one output during translation, p. 58

At three ordered cuts, the middle height never exceeds both outer heights.
This follows by testing the maximizing ancestor at the middle cut against
the cut that agrees with it there. The output therefore decreases up to
a minimum and then increases. All three extremal heights lie in one
interval of radius `U` about the unmodified output.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Profile
open Stationary

/-- The final translated row. -/
def lifted (h : Row) (a : ℝ) : Row := fun i => h (i + 1) + a

/-- The initial row of the segment indexed by `x`. -/
def cutRow (h : Row) (a : ℝ) (x : ℤ) : Row := segment h x a (h x)

def cutOutput (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (a : ℝ) (x : ℤ) : ℝ :=
  Qs w s (cutRow h a x) j

/-- Each summand is the total variation on that segment by monotonicity. -/
def translationVariation (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (a : ℝ) : ℝ :=
  ∑ x ∈ Finset.Icc (j - s) j, |cutOutput w h j s a (x + 1) - cutOutput w h j s a x|

/-- Signed displacement of the stationary output during the translation. -/
def Dstar (j : ℤ) (s : ℕ) (a : ℝ) (σ : State) : ℝ :=
  Qs (later s σ) s (lifted (pinned (-(s:ℤ)) σ) a) j -
    Qs (later s σ) s (pinned (-(s:ℤ)) σ) j

theorem cutRow_apply (h : Row) (a : ℝ) (x i : ℤ) :
    cutRow h a x i = if i < x then lifted h a i else h i := by
  unfold cutRow segment lifted
  split_ifs <;> first | rfl | subst_vars; rfl

theorem cutOutput_start (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (a : ℝ) :
    cutOutput w h j s a (j - s) = Qs w s h j := by
  refine (ancestor_congr w ?_).1
  intro i hi
  rw [cutRow_apply, ite_eq_right (not_lt.mpr hi.1)]

theorem cutOutput_finish (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (a : ℝ) :
    cutOutput w h j s a (j + 1) = Qs w s (lifted h a) j := by
  refine (ancestor_congr w ?_).1
  intro i hi
  rw [cutRow_apply, ite_eq_left (hi.2.trans_lt (lt_add_one _))]

theorem cutOutput_between (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (a : ℝ)
    {x y z : ℤ} (hxy : x ≤ y) (hyz : y ≤ z) :
    cutOutput w h j s a y ≤ max (cutOutput w h j s a x) (cutOutput w h j s a z) := by
  let i := ancestor w s (cutRow h a y) j
  have hi : i ∈ Icc (j - s) j := ancestor_mem _ _ _ _
  have he : cutOutput w h j s a y =
      routeWeight w s j i + cutRow h a y i := (ancestor_attains ..).symm
  rw [he]
  rcases lt_or_ge i y with hlt | hge
  · have hc : cutRow h a y i = cutRow h a z i := by
      simp only [cutRow_apply, hlt, hlt.trans_le hyz, ↓reduceIte]
    rw [hc]
    exact le_max_of_le_right (routeWeight_le w _ hi)
  · have hc : cutRow h a y i = cutRow h a x i := by
      simp only [cutRow_apply, not_lt.mpr hge, not_lt.mpr (hxy.trans hge), ↓reduceIte]
    rw [hc]
    exact le_max_of_le_left (routeWeight_le w _ hi)

theorem abs_Qs_sub_le_of_cone (w : ℕ → Row) (s : ℕ) (j : ℤ) {h g : Row} {U : ℝ}
    (hb : ∀ i ∈ Icc (j - s) j, |h i - g i| ≤ U) :
    |Qs w s h j - Qs w s g j| ≤ U := by
  have ha (h g : Row) (hg : ∀ i ∈ Icc (j - s) j, |h i - g i| ≤ U) :
      Qs w s h j ≤ Qs w s g j + U := by
    have hh : ∀ i ∈ Icc (j - s) j, h i ≤ g i + U := by
      intro i hi
      linarith only [(abs_le.mp (hg i hi)).2]
    have hm := Qs_le_of_cone (g := fun i => g i + U) hh w
    rwa [Qs_add_const] at hm
  have hr := ha g h fun i hi => by rw [abs_sub_comm]; exact hb i hi
  rw [abs_le]
  constructor <;> linarith only [ha h g hb, hr]

theorem cutOutput_close (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (a : ℝ) {U : ℝ}
    (hU : ∀ i ∈ Icc (j - s) j, |h (i+1) + a - h i| ≤ U) (x : ℤ) :
    |cutOutput w h j s a x - Qs w s h j| ≤ U := by
  apply abs_Qs_sub_le_of_cone
  intro i hi
  rw [cutRow_apply]
  split
  · exact hU i hi
  · rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans (hU i hi)

theorem sum_Ico_step (f : ℤ → ℝ) {l r : ℤ} (hlr : l ≤ r) :
    ∑ i ∈ Finset.Ico l r, (f (i + 1) - f i) = f r - f l := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = l + n := ⟨(r-l).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Finset.Ico l (l + (↑(n+1:ℕ) : ℤ)) =
        insert (l + n) (Finset.Ico l (l + n)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih (by omega), Nat.cast_succ, ← add_assoc]
    ring

private theorem variation_of_between (f : ℤ → ℝ) {l r : ℤ} (hlr : l ≤ r)
    (hf : ∀ {x y z}, x ≤ y → y ≤ z → f y ≤ max (f x) (f z))
    {U b : ℝ} (hb : ∀ i, |f i - b| ≤ U) :
    ∑ i ∈ Finset.Ico l r, |f (i + 1) - f i| ≤ 4 * U := by
  obtain ⟨m, hm, hmin⟩ := (Finset.Icc l r).exists_min_image f
    ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩⟩
  obtain ⟨hlm, hmr⟩ := Finset.mem_Icc.mp hm
  have h₁ : ∑ i ∈ Finset.Ico l m, |f (i + 1) - f i| = f l - f m := by
    have e := sum_Ico_step (fun i => -f i) hlm
    rw [neg_sub_neg] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i hi
    rw [Finset.mem_Ico] at hi
    have h := hf (lt_add_one i).le (show i + 1 ≤ m by omega)
    rw [max_eq_left (hmin i (Finset.mem_Icc.mpr (by omega)))] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  have h₂ : ∑ i ∈ Finset.Ico m r, |f (i + 1) - f i| = f r - f m := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (sum_Ico_step f hmr)
    intro i hi
    rw [Finset.mem_Ico] at hi
    have h := hf hi.1 (lt_add_one i).le
    rw [max_eq_right (hmin _ (Finset.mem_Icc.mpr (by omega)))] at h
    exact abs_of_nonneg (sub_nonneg.mpr h)
  rw [← Finset.Ico_union_Ico_eq_Ico hlm hmr,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive ..), h₁, h₂]
  linarith only [(abs_le.mp (hb l)).2, (abs_le.mp (hb m)).1, (abs_le.mp (hb r)).2]

theorem translationVariation_le (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (a : ℝ) {U : ℝ}
    (hU : ∀ i ∈ Icc (j - s) j, |h (i+1) + a - h i| ≤ U) :
    translationVariation w h j s a ≤ 4 * U := by
  have he : Finset.Icc (j - s) j = Finset.Ico (j - s) (j + 1) := by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [translationVariation, he]
  exact variation_of_between _ (by omega) (cutOutput_between w h j s a)
    (cutOutput_close w h j s a hU)

end LPP.Profile
