module

public import LPP.Profile.Ancestor

/-!
# Maximum over the finite cone of origins, pp. 52–54

For each reachable origin we compute the best additive weight between
the input and the output. The coefficient of that origin's input height
is one. A predecessor comparison also shows that the deterministic tie
rule selects the least of all maximizing origins.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Profile

/-- Best weight excluding the height of the initial profile. Only entries
with `i - s ≤ k ≤ i` are used. -/
def routeWeight (w : ℕ → Row) : ℕ → ℤ → ℤ → ℝ
  | 0, _, _ => 0
  | s+1, i, k => w s i +
      if k = i then routeWeight w s i k
      else if k < i-s then routeWeight w s (i-1) k
      else max (routeWeight w s (i-1) k) (routeWeight w s i k)

variable {w : ℕ → Row} {s : ℕ} {h g : Row} {i k : ℤ}

private theorem routeWeight_pred (w : ℕ → Row) (hk : k ∈ Icc (i - ((s+1 : ℕ) : ℤ)) i) :
    ∃ j : ℤ, (j = i-1 ∨ j = i) ∧ k ∈ Icc (j-s) j ∧
      routeWeight w (s+1) i k = w s i + routeWeight w s j k := by
  rw [mem_Icc] at hk
  rw [routeWeight]
  split_ifs with he hl
  · exact ⟨i,Or.inr rfl,mem_Icc.mpr (by omega),rfl⟩
  · exact ⟨i-1,Or.inl rfl,mem_Icc.mpr (by omega),rfl⟩
  · rcases max_choice (routeWeight w s (i-1) k) (routeWeight w s i k) with heq | heq
    · exact ⟨i-1,Or.inl rfl,mem_Icc.mpr (by omega),congrArg _ heq⟩
    · exact ⟨i,Or.inr rfl,mem_Icc.mpr (by omega),congrArg _ heq⟩

private theorem routeWeight_left (w : ℕ → Row) (hk : k ∈ Icc (i-1-s) (i-1)) :
    w s i + routeWeight w s (i-1) k ≤ routeWeight w (s+1) i k := by
  rw [routeWeight, ite_eq_right (show k ≠ i by have := hk.2; omega)]
  apply add_le_add le_rfl
  split
  · exact le_rfl
  · exact le_max_left _ _

private theorem routeWeight_right (w : ℕ → Row) (hk : k ∈ Icc (i-s) i) :
    w s i + routeWeight w s i k ≤ routeWeight w (s+1) i k := by
  rw [routeWeight, ite_eq_right (not_lt.mpr hk.1)]
  apply add_le_add le_rfl
  split
  · exact le_rfl
  · exact le_max_right _ _

/-- The output dominates each score. Equality implies the chosen ancestor
is no farther right than the specified origin. -/
theorem routeWeight_le_and_leftmost (w : ℕ → Row) (h : Row) (hk : k ∈ Icc (i-s) i) :
    routeWeight w s i k + h k ≤ Qs w s h i ∧
    (routeWeight w s i k + h k = Qs w s h i → ancestor w s h i ≤ k) := by
  induction s generalizing i with
  | zero =>
    obtain rfl : k = i := by simp at hk; exact hk
    simp [routeWeight]
  | succ s ih =>
    obtain ⟨j,hj,hk',he⟩ := routeWeight_pred w hk
    obtain ⟨hb,hc⟩ := ih hk'
    have hu : Qs w s h j ≤ max (Qs w s h (i-1)) (Qs w s h i) := by
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [he, add_assoc, Qs_succ, update]
    refine ⟨add_le_add le_rfl (hb.trans hu), fun ha => ?_⟩
    have heq := add_left_cancel ha
    have he' := hb.antisymm (hu.trans_eq heq.symm)
    refine le_trans ?_ (hc he')
    rw [ancestor_succ]
    split <;> apply ancestor_mono
    · omega
    · rename_i hlt
      have hne : j ≠ i-1 := by
        rintro rfl
        exact hlt ((le_max_right _ _).trans_eq (heq.symm.trans he'))
      omega

theorem routeWeight_le (w : ℕ → Row) (h : Row) (hk : k ∈ Icc (i-s) i) :
    routeWeight w s i k + h k ≤ Qs w s h i :=
  (routeWeight_le_and_leftmost w h hk).1

theorem ancestor_le_of_eq (hk : k ∈ Icc (i-s) i)
    (he : routeWeight w s i k + h k = Qs w s h i) : ancestor w s h i ≤ k :=
  (routeWeight_le_and_leftmost w h hk).2 he

theorem ancestor_attains (w : ℕ → Row) (s : ℕ) (h : Row) (i : ℤ) :
    routeWeight w s i (ancestor w s h i) + h (ancestor w s h i) = Qs w s h i := by
  refine le_antisymm (routeWeight_le w h (ancestor_mem w s h i)) ?_
  induction s generalizing i with
  | zero => simp [routeWeight]
  | succ s ih =>
    rw [ancestor_succ, Qs_succ, update]
    split
    · rename_i hl
      rw [max_eq_left hl]
      refine (add_le_add le_rfl (ih (i-1))).trans ?_
      rw [← add_assoc]
      exact add_le_add (routeWeight_left w (ancestor_mem w s h (i-1))) le_rfl
    · rename_i hr
      rw [max_eq_right (le_of_not_ge hr)]
      refine (add_le_add le_rfl (ih i)).trans ?_
      rw [← add_assoc]
      exact add_le_add (routeWeight_right w (ancestor_mem w s h i)) le_rfl

theorem Qs_eq_iSup (w : ℕ → Row) (s : ℕ) (h : Row) (i : ℤ) :
    Qs w s h i = ⨆ k : Icc (i-s) i, routeWeight w s i k + h k := by
  symm
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨⟨_,ancestor_mem w s h i⟩,ancestor_attains w s h i⟩
  · rintro _ ⟨k,rfl⟩
    exact routeWeight_le w h k.property

/-- Lowering competing origins preserves both the output and its leftmost
ancestor if the selected input height is unchanged. -/
theorem ancestor_of_lower (hle : g ≤ h) (he : g (ancestor w s h i) = h (ancestor w s h i)) :
    Qs w s g i = Qs w s h i ∧ ancestor w s g i = ancestor w s h i := by
  have hm := ancestor_mem w s h i
  have ha := routeWeight_le w g hm
  rw [he, ancestor_attains] at ha
  have hq := (Qs_mono w s hle i).antisymm ha
  refine ⟨hq,le_antisymm (ancestor_le_of_eq hm ?_) ?_⟩
  · rw [he, ancestor_attains, hq]
  · have hm' := ancestor_mem w s g i
    refine ancestor_le_of_eq hm' (le_antisymm (routeWeight_le w h hm') ?_)
    rw [← hq, ← ancestor_attains w s g i]
    exact add_le_add le_rfl (hle _)

theorem Qs_le_of_cone (hle : ∀ k ∈ Icc (i-s) i, h k ≤ g k) (w : ℕ → Row) :
    Qs w s h i ≤ Qs w s g i := by
  have hm := ancestor_mem w s h i
  rw [← ancestor_attains w s h i]
  exact (add_le_add le_rfl (hle _ hm)).trans (routeWeight_le w g hm)

theorem ancestor_congr (w : ℕ → Row) (he : EqOn h g (Icc (i-s) i)) :
    Qs w s h i = Qs w s g i ∧ ancestor w s h i = ancestor w s g i := by
  have hq := (Qs_le_of_cone (fun _ hk => (he hk).le) w).antisymm
    (Qs_le_of_cone (fun _ hk => (he hk).ge) w)
  have hh := ancestor_mem w s h i
  have hg := ancestor_mem w s g i
  refine ⟨hq, (ancestor_le_of_eq hg ?_).antisymm (ancestor_le_of_eq hh ?_)⟩
  · rw [he hg, ancestor_attains, hq]
  · rw [← he hh, ancestor_attains, hq]

theorem measurable_routeWeight (s : ℕ) (i k : ℤ) :
    Measurable (fun w => routeWeight w s i k) := by
  induction s generalizing i with
  | zero => exact measurable_const
  | succ s ih =>
    simp only [routeWeight]
    split_ifs <;> apply Measurable.add ((measurable_pi_apply i).comp
      (measurable_pi_apply s))
    · exact ih i
    · exact ih (i-1)
    · exact (ih (i-1)).max (ih i)

end LPP.Profile
