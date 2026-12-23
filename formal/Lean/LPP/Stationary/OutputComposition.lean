module

public import LPP.Stationary.Output
import Mathlib.Tactic.Linarith

/-!
# Composition of finite row updates

Every path from the bottom to the top crosses the cut between the two
blocks once. Its score splits there, with both endpoints of each block
included. The output identity holds at attained maxima without a
uniqueness hypothesis for the maximizing origin or path.
-/

@[expose] public section
noncomputable section

namespace LPP.Stationary

variable {ω : Environment} {h g : ℤ → ℝ} {s t : ℕ} {i j k : ℤ} {v : ℝ}

private theorem split_at_row {x y : Site} (ω : Environment) (a : Path x y)
    {r : ℤ} (hx : x.2 < r) (hy : r ≤ y.2) :
    ∃ (z : Site) (_ : z.2 + 1 = r) (b : Path x z) (c : Path (north z) y),
      a.departure ω = b.departure ω + ω z + c.departure ω := by
  induction a with
  | nil x => omega
  | @cons x z y e a ih =>
    rw [Path.departure_cons]
    by_cases hz : z.2 < r
    · obtain ⟨w, hw, b, c, h⟩ := ih hz hy
      refine ⟨w, hw, Path.cons e b, c, ?_⟩
      rw [Path.departure_cons, h]
      ring
    rcases e with rfl | rfl
    · exact (hz hx).elim
    have he : x.2 + 1 = r := by simp only [north] at hz; omega
    exact ⟨x, he, Path.nil _, a, by simp⟩

theorem originValue_time (ω : Environment) (hs : 0 < s) (t : ℕ) (hij : i ≤ j) :
    originValue (translate (0, -(t : ℤ)) ω) hs hij =
      passage ω (x := (i, -((s + t : ℕ) : ℤ))) (y := (j, -(t : ℤ) - 1))
        ⟨hij, by dsimp; omega⟩ + ω (j, -(t : ℤ) - 1) := by
  have h₁ : -(s : ℤ) + -(t : ℤ) = -((s + t : ℕ) : ℤ) := by omega
  have h₂ : -1 + -(t : ℤ) = -(t : ℤ) - 1 := by omega
  simp only [originValue, passage_translate, translate, Prod.mk_add_mk, add_zero, h₁, h₂]

theorem originValue_append_le (ω : Environment) (hs : 0 < s) (ht : 0 < t)
    (hij : i ≤ j) (hjk : j ≤ k) :
    originValue (translate (0, -(t : ℤ)) ω) hs hij + originValue ω ht hjk ≤
      originValue ω (Nat.add_pos_left hs t) (hij.trans hjk) := by
  have he := rowValue_superadditive ω 0 0 (x := (i, -((s + t : ℕ) : ℤ)))
    (y := (j, -(t : ℤ) - 1)) (z := (k, -1)) ⟨hij, by dsimp; omega⟩
      ⟨hjk, by dsimp [north]; omega⟩
  rw [originValue_time]
  simpa only [rowValue, zero_mul, sub_zero, north, sub_add_cancel, originValue] using he

theorem originValue_split_le (ω : Environment) (hs : 0 < s) (ht : 0 < t)
    (hik : i ≤ k) :
    ∃ j, ∃ hij : i ≤ j, ∃ hjk : j ≤ k, originValue ω (Nat.add_pos_left hs t) hik ≤
      originValue (translate (0, -(t : ℤ)) ω) hs hij + originValue ω ht hjk := by
  obtain ⟨a, ha⟩ := exists_geodesic ω (x := (i, -((s + t : ℕ) : ℤ)))
    (y := (k, -1)) ⟨hik, by dsimp; omega⟩
  obtain ⟨⟨j, l⟩, hl, b, c, h⟩ := split_at_row ω a (r := -(t : ℤ))
    (by dsimp; omega) (by dsimp; omega)
  have he : l = -(t : ℤ) - 1 := by simp only at hl; omega
  subst l
  refine ⟨j, b.le.1, c.le.1, ?_⟩
  have hh := h.trans_le (add_le_add (add_le_add (b.departure_le ω) le_rfl) (c.departure_le ω))
  simp only [north, sub_add_cancel, ha] at hh
  rw [originValue_time]
  unfold originValue
  rw [← add_assoc]
  exact add_le_add hh le_rfl


/-- At an intermediate row, one needs attainment only at the columns
reachable from the final output column. -/
theorem isOutput_add_iff (hg : ∀ k ≥ i, IsOutput ω h t k (g k)) :
    IsOutput ω h (s + t) i v ↔ IsOutput (translate (0, -(t : ℤ)) ω) g s i v := by
  rcases s.eq_zero_or_pos with rfl | hs
  · rw [zero_add, isOutput_zero]
    exact ⟨fun hv ↦ hv.unique (hg i le_rfl), fun he ↦ he.symm ▸ hg i le_rfl⟩
  rcases t.eq_zero_or_pos with rfl | ht
  · have hw : translate (0, 0) ω = ω := funext fun z ↦ congrArg ω (add_zero z)
    rw [Nat.cast_zero, neg_zero, hw, add_zero]
    exact ⟨fun hv ↦ hv.congr fun k hk ↦ (isOutput_zero.mp (hg k hk)).symm,
      fun hv ↦ hv.congr fun k hk ↦ isOutput_zero.mp (hg k hk)⟩
  let W := translate (0, -(t : ℤ)) ω
  have hst := Nat.add_pos_left hs t
  constructor
  · intro hv
    have hu (j : ℤ) (hij : i ≤ j) : originValue W hs hij + g j ≤ v := by
      obtain ⟨k, hjk, he⟩ := (hg j hij).attained ht
      rw [he, ← add_assoc]
      exact (add_le_add (originValue_append_le ω hs ht hij hjk) le_rfl).trans
        (hv.le hst (hij.trans hjk))
    obtain ⟨k, hik, he⟩ := hv.attained hst
    obtain ⟨j, hij, hjk, hb⟩ := originValue_split_le ω hs ht hik
    refine (isOutput_pos hs).mpr ⟨hu, j, hij, le_antisymm ?_ (hu j hij)⟩
    rw [he]
    refine (add_le_add hb le_rfl).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl ((hg j hij).le ht hjk)
  · intro hv
    have hu (k : ℤ) (hik : i ≤ k) : originValue ω hst hik + h k ≤ v := by
      obtain ⟨j, hij, hjk, hb⟩ := originValue_split_le ω hs ht hik
      refine (add_le_add hb le_rfl).trans ?_
      rw [add_assoc]
      exact (add_le_add le_rfl ((hg j hij).le ht hjk)).trans (hv.le hs hij)
    obtain ⟨j, hij, he⟩ := hv.attained hs
    obtain ⟨k, hjk, he'⟩ := (hg j hij).attained ht
    refine (isOutput_pos hst).mpr ⟨hu, k, hij.trans hjk,
      le_antisymm ?_ (hu k (hij.trans hjk))⟩
    rw [he, he', ← add_assoc]
    exact add_le_add (originValue_append_le ω hs ht hij hjk) le_rfl

theorem IsOutput.comp (hv : IsOutput (translate (0, -(t : ℤ)) ω) g s i v)
    (hg : ∀ k ≥ i, IsOutput ω h t k (g k)) :
    IsOutput ω h (s + t) i v :=
  (isOutput_add_iff hg).mpr hv

theorem IsOutput.split (hv : IsOutput ω h (s + t) i v)
    (hg : ∀ k ≥ i, IsOutput ω h t k (g k)) :
    IsOutput (translate (0, -(t : ℤ)) ω) g s i v :=
  (isOutput_add_iff hg).mp hv

/-- The outer supremum need not be attained. It suffices that the
intermediate maxima are attained at every reachable column. -/
theorem output_comp_of_isOutput (hg : ∀ k ≥ i, IsOutput ω h t k (g k)) :
    output (translate (0, -(t : ℤ)) ω) g s i = output ω h (s + t) i := by
  rcases s.eq_zero_or_pos with rfl | hs
  · rw [output_zero, zero_add]
    exact (hg i le_rfl).eq_output
  rcases t.eq_zero_or_pos with rfl | ht
  · have hw : translate (0, 0) ω = ω := funext fun z ↦ congrArg ω (add_zero z)
    rw [Nat.cast_zero, neg_zero, hw, add_zero, output_pos _ _ hs, output_pos _ _ hs]
    exact congrArg iSup (funext fun k ↦ congrArg _ (isOutput_zero.mp (hg k.1 k.2)))
  rw [output_pos _ _ hs, output_pos _ _ (Nat.add_pos_left hs t)]
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨⟨j, hij⟩, rfl⟩
    obtain ⟨k, hjk, he⟩ := (hg j hij).attained ht
    refine ⟨_, ⟨⟨k, hij.trans hjk⟩, rfl⟩, ?_⟩
    dsimp only
    rw [he, ← add_assoc]
    exact add_le_add (originValue_append_le ω hs ht hij hjk) le_rfl
  · rintro _ ⟨⟨k, hik⟩, rfl⟩
    obtain ⟨j, hij, hjk, hb⟩ := originValue_split_le ω hs ht hik
    refine ⟨_, ⟨⟨j, hij⟩, rfl⟩, (add_le_add hb le_rfl).trans ?_⟩
    rw [add_assoc]
    exact add_le_add le_rfl ((hg j hij).le ht hjk)

theorem output_comp (hg : ∀ k ≥ i, IsOutput ω h t k (output ω h t k)) :
    output (translate (0, -(t : ℤ)) ω) (output ω h t) s i = output ω h (s + t) i :=
  output_comp_of_isOutput hg

end LPP.Stationary


