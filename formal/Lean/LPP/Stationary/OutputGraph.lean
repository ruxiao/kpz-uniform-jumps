module

public import LPP.Stationary.OutputComposition
public import LPP.Stationary.Permutation
import Mathlib.Tactic.Linarith

/-!
# The first update on a translated segment, p. 32

The coupled profile agrees at every column with the path maximum for
the inserted row. The one-step recursion is pinned down by the translated
tail, where the underlying maximum is already known to be attained.
-/

@[expose] public section
noncomputable section

namespace LPP.Stationary.Coupling

variable {ω η : Environment} {h y : ℤ → ℝ} {i j k r m : ℤ} {v U p q : ℝ}

theorem originValue_one_self (ω : Environment) (i : ℤ) :
    originValue ω (s := 1) (by decide) (le_refl i) = ω (i, -1) := by
  simp [originValue]

theorem originValue_one_right (ω : Environment) (hik : i + 1 ≤ k) :
    originValue ω (s := 1) (by decide) (show i ≤ k by omega) =
      ω (i, -1) + originValue ω (s := 1) (by decide) hik := by
  have he : Step (i, -1) (i + 1, -1) := Or.inl rfl
  have hl : ((i, -1) : Site) ≤ (k, -1) := ⟨by dsimp; omega, le_rfl⟩
  have hl' : ((i + 1, -1) : Site) ≤ (k, -1) := ⟨hik, le_rfl⟩
  unfold originValue
  simp only [Nat.cast_one, ← add_assoc]
  apply le_antisymm
  · obtain ⟨a, ha⟩ := exists_geodesic ω hl
    rw [← ha]
    cases a with
    | nil => omega
    | @cons _ z _ e b =>
      rw [Path.departure_cons]
      rcases e with rfl | rfl
      · exact add_le_add (add_le_add le_rfl (b.departure_le ω)) le_rfl
      · have h := b.le.2
        dsimp [north] at h
        omega
  · obtain ⟨b, hb⟩ := exists_geodesic ω hl'
    rw [← hb]
    exact add_le_add ((Path.cons he b).departure_le ω) le_rfl

theorem one_step (hv : IsOutput ω h 1 (i + 1) v) :
    IsOutput ω h 1 i (max (h i) v + ω (i, -1)) := by
  have hs : 0 < (1 : ℕ) := by decide
  refine (isOutput_pos hs).mpr ⟨fun k hk ↦ ?_, ?_⟩
  · rcases hk.eq_or_lt with rfl | hlt
    · rw [originValue_one_self, add_comm]
      exact add_le_add (le_max_left _ _) le_rfl
    have h' : i + 1 ≤ k := by omega
    rw [originValue_one_right ω h', add_assoc, add_comm]
    exact add_le_add ((hv.le hs h').trans (le_max_right _ _)) le_rfl
  rcases le_total v (h i) with hle | hle
  · exact ⟨i, le_rfl, by rw [max_eq_left hle, originValue_one_self, add_comm]⟩
  obtain ⟨k, hk, he⟩ := hv.attained hs
  refine ⟨k, by omega, ?_⟩
  rw [max_eq_right hle, he, originValue_one_right ω hk]
  ring

theorem rowStep_of_isOutput (hy : ∀ i, IsOutput ω h 1 i (y i)) :
    RowStep h (fun k ↦ ω (k, -1)) y :=
  fun i ↦ (hy i).unique (one_step (hy (i + 1)))

theorem originValue_one_congr (hik : i ≤ k) (hw : ∀ j ≥ i, ω (j, -1) = η (j, -1)) :
    originValue ω (s := 1) (by decide) hik = originValue η (s := 1) (by decide) hik := by
  let hl : ((i, -1) : Site) ≤ (k, -1) := ⟨hik, le_rfl⟩
  have he (z : Site) (hi : ((i, -1) : Site) ≤ z) (hk : z ≤ (k, -1)) : ω z = η z := by
    have h : z.2 = -1 := le_antisymm hk.2 hi.2
    simpa only [← h, Prod.mk.eta] using hw z.1 hi.1
  have hp : passage ω hl = passage η hl :=
    le_antisymm (passage_mono_on _ fun z hi hk ↦ (he z hi hk.le).le)
      (passage_mono_on _ fun z hi hk ↦ (he z hi hk.le).ge)
  simp only [originValue, Nat.cast_one, hp, hw _ hik]

theorem one_congr (hv : IsOutput ω h 1 i v)
    (hw : ∀ j ≥ i, ω (j, -1) = η (j, -1)) :
    IsOutput η h 1 i v := by
  have hs : 0 < (1 : ℕ) := by decide
  refine (isOutput_pos hs).mpr ⟨fun k hk ↦ ?_, ?_⟩
  · rw [← originValue_one_congr hk hw]
    exact hv.le hs hk
  obtain ⟨k, hk, he⟩ := hv.attained hs
  exact ⟨k, hk, by rw [← originValue_one_congr hk hw, he]⟩


theorem after_isOutput_one (hy : ∀ i, IsOutput ω h 1 i (y i))
    (hw : ∀ k, η (k, -1) = insertWeight (fun k ↦ ω (k, -1)) r U k)
    (hU : 0 ≤ U) (x : ℝ) (i : ℤ) :
    IsOutput η (segment h r x) 1 i (after h (fun k ↦ ω (k, -1)) y r U x i) := by
  suffices ∀ n : ℕ, ∀ i : ℤ, r - i < n →
      IsOutput η (segment h r x) 1 i (after h (fun k ↦ ω (k, -1)) y r U x i) from
    this ((r - i).toNat + 1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    have hri : r < i := by omega
    rw [after_above _ _ _ _ _ _ hri]
    have hv := (IsOutput.spatial (i := i) (j := -1) (hy (i + -1))).add_const 1
    refine (one_congr hv ?_).congr ?_
    · intro k hk
      have hrk : r < k := hri.trans_le hk
      simp [translate, Prod.mk_add_mk, hw, insertWeight, hrk, sub_eq_add_neg]
    · intro k hk
      have hrk : r < k := hri.trans_le hk
      simp [segment, hrk.not_gt, hrk.ne', sub_eq_add_neg]
  | succ n ih =>
    intro i hi
    rw [after_step (rowStep_of_isOutput hy) r U x hU i, ← hw i]
    exact one_step (ih (i + 1) (by omega))

theorem after_isOutput (hm : m < 0) (ho : Optimal p q ω)
    (hw : ∀ z, ω z ∈ Set.Icc (0 : ℝ) 1) (r : ℤ) (x : ℝ) (i : ℤ) :
    IsOutput (translate (0, m + 1) (permute (insertPerm hm r) ω))
      (segment (fun k ↦ profile p q ω (k, m + 1)) r x) 1 i
      (after (fun k ↦ profile p q ω (k, m + 1)) (fun k ↦ ω (k, m))
        (fun k ↦ profile p q ω (k, m)) r (ω (r, 0)) x i) := by
  have hy (k : ℤ) : IsOutput (translate (0, m + 1) ω)
      (fun j ↦ profile p q ω (j, m + 1)) 1 k (profile p q ω (k, m)) := by
    simpa only [Nat.cast_one, add_sub_cancel_right] using
      ho.output (r := m + 1) (by omega) 1 k
  have ht (ξ : Environment) :
      (fun k ↦ translate (0, m + 1) ξ (k, -1)) = (fun k ↦ ξ (k, m)) := by
    funext k
    simp [translate, Prod.mk_add_mk, show -1 + (m + 1) = m by omega]
  have he (k : ℤ) : translate (0, m + 1) (permute (insertPerm hm r) ω) (k, -1) =
      insertWeight (fun j ↦ translate (0, m + 1) ω (j, -1)) r (ω (r, 0)) k := by
    rw [ht ω]
    exact (congrFun (ht _) k).trans (congrFun (insert_row hm r ω) k)
  simpa only [ht ω] using after_isOutput_one hy he (hw (r, 0)).1 x i

/-- The graph-side response after the remaining rows equals the original
segment response after one additional row in the permuted environment. -/
theorem output_after (hm : m < 0) (ho : Optimal p q ω)
    (hw : ∀ z, ω z ∈ Set.Icc (0 : ℝ) 1) (r : ℤ) (x : ℝ) (s : ℕ) (i : ℤ) :
    output (translate (0, m) ω)
      (after (fun k ↦ profile p q ω (k, m + 1)) (fun k ↦ ω (k, m))
        (fun k ↦ profile p q ω (k, m)) r (ω (r, 0)) x) s i =
    output (translate (0, m + 1) (permute (insertPerm hm r) ω))
      (segment (fun k ↦ profile p q ω (k, m + 1)) r x) (s + 1) i := by
  refine Eq.trans ?_ (output_comp_of_isOutput (fun k _ ↦ after_isOutput hm ho hw r x k))
  refine output_congr ?_ (fun _ _ ↦ rfl)
  intro z _ hz
  have he : z + (0, -((1 : ℕ) : ℤ)) + (0, m + 1) = z + (0, m) := by
    rw [add_assoc]
    simp [Prod.mk_add_mk, show -1 + (m + 1) = m by omega]
  unfold translate
  rw [he]
  exact (insert_fixed hm r ω _ (by simp only [Prod.snd_add]; omega)
    (by simp only [Prod.snd_add]; omega)).symm

end LPP.Stationary.Coupling

