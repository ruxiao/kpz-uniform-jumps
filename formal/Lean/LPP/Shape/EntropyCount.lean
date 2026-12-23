module

public import LPP.Paths.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting directed paths by binary entropy

Proved as on p. 29. Give each east step weight `a` and each north step
weight `b`, with `a + b = 1`. Summing these products over paths to a fixed
endpoint gives at most one. Taking the weights proportional to the two
displacements gives the entropy estimate, including the axes.
-/

@[expose] public section

open Real

noncomputable section

namespace LPP.Path

variable {x y : Site}

private theorem card_le_first_steps (hne : x ≠ y) :
    Nat.card (Path x y) ≤ Nat.card (Path (east x) y) + Nat.card (Path (north x) y) := by
  let f : Path (east x) y ⊕ Path (north x) y → Path x y :=
    Sum.elim (cons (Or.inl rfl)) (cons (Or.inr rfl))
  rw [← Nat.card_sum]
  apply Nat.card_le_card_of_surjective f
  intro p
  cases p with
  | nil => exact (hne rfl).elim
  | cons e q =>
    rcases e with rfl | rfl
    · exact ⟨.inl q, rfl⟩
    · exact ⟨.inr q, rfl⟩

private theorem card_zero_of_not_le (h : ¬ x ≤ y) : Nat.card (Path x y) = 0 := by
  have : IsEmpty (Path x y) := ⟨fun p ↦ h p.le⟩
  exact Nat.card_of_isEmpty

private theorem card_weighted_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (n : ℕ) (hn : layer y - layer x < n) :
    Nat.card (Path x y) * a ^ (y.1 - x.1).toNat * b ^ (y.2 - x.2).toNat ≤ 1 := by
  induction n generalizing x with
  | zero =>
    have hnle : ¬ x ≤ y := by
      intro h
      have := layer_mono h
      omega
    simp [card_zero_of_not_le hnle]
  | succ n ih =>
    by_cases heq : x = y
    · subst y
      have : Subsingleton (Path x x) := ⟨fun p q ↦ p.eq_nil.trans q.eq_nil.symm⟩
      have : Nonempty (Path x x) := ⟨nil x⟩
      simp [Nat.card_unique]
    have he :
        Nat.card (Path (east x) y) * a ^ (y.1 - x.1).toNat * b ^ (y.2 - x.2).toNat ≤ a := by
      by_cases h : east x ≤ y
      · have hx : x.1 + 1 ≤ y.1 := h.1
        have hpow : (y.1 - x.1).toNat = (y.1 - (east x).1).toNat + 1 := by
          simp only [east]
          omega
        rw [hpow, pow_succ]
        calc
          _ = Nat.card (Path (east x) y) * a ^ (y.1 - (east x).1).toNat *
              b ^ (y.2 - (east x).2).toNat * a := by simp only [east]; ring
          _ ≤ 1 * a := mul_le_mul_of_nonneg_right
            (ih (by simp only [east, layer] at *; omega)) ha
          _ = a := one_mul a
      · simpa only [card_zero_of_not_le h, Nat.cast_zero, zero_mul] using ha
    have hv :
        Nat.card (Path (north x) y) * a ^ (y.1 - x.1).toNat * b ^ (y.2 - x.2).toNat ≤ b := by
      by_cases h : north x ≤ y
      · have hy : x.2 + 1 ≤ y.2 := h.2
        have hpow : (y.2 - x.2).toNat = (y.2 - (north x).2).toNat + 1 := by
          simp only [north]
          omega
        rw [hpow, pow_succ, ← mul_assoc]
        exact mul_le_of_le_one_left hb (ih (x := north x)
          (by simp only [north, layer] at *; omega))
      · simpa only [card_zero_of_not_le h, Nat.cast_zero, zero_mul] using hb
    have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_first_steps heq)
    rw [Nat.cast_add] at hc
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (pow_nonneg ha _)) (pow_nonneg hb _)).trans ?_
    rw [add_mul, add_mul]
    exact (add_le_add he hv).trans_eq hab

theorem card_weighted {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : Site) :
    Nat.card (Path x y) * a ^ (y.1 - x.1).toNat * b ^ (y.2 - x.2).toNat ≤ 1 :=
  card_weighted_aux ha hb hab ((layer y - layer x).toNat + 1) (by omega)

private theorem pow_ratio {m : ℤ} (hm : 0 ≤ m) {n : ℝ} (hn : 0 < n) :
    ((m : ℝ) / n) ^ m.toNat = exp (m * log (m / n)) := by
  rcases hm.eq_or_lt with rfl | hp
  · simp
  have hp' : 0 < (m : ℝ) / n := div_pos (by exact_mod_cast hp) hn
  have he := exp_nat_mul (log (m / n)) m.toNat
  rw [exp_log hp', ← Int.cast_natCast, Int.toNat_of_nonneg hm] at he
  exact he.symm

/-- Path count in the entropy estimate on p. 29, including both endpoints. -/
theorem card_le_exp_binEntropy (hxy : x ≤ y) (hn : 0 < layer y - layer x) :
    (Nat.card (Path x y) : ℝ) ≤
      exp (((layer y - layer x : ℤ) : ℝ) *
        binEntropy (((y.1 - x.1 : ℤ) : ℝ) / ((layer y - layer x : ℤ) : ℝ))) := by
  let n := ((layer y - layer x : ℤ) : ℝ)
  let i := y.1 - x.1
  let j := y.2 - x.2
  have hi : 0 ≤ i := sub_nonneg.mpr hxy.1
  have hj : 0 ≤ j := sub_nonneg.mpr hxy.2
  have hn' : 0 < n := Int.cast_pos.mpr hn
  have hij : (i : ℝ) + j = n := by
    simp only [i, j, n, layer, Int.cast_add, Int.cast_sub]
    ring
  have hab : (i : ℝ) / n + (j : ℝ) / n = 1 := by rw [← add_div, hij, div_self hn'.ne']
  have hw := card_weighted (div_nonneg (show 0 ≤ (i : ℝ) by exact_mod_cast hi) hn'.le)
    (div_nonneg (show 0 ≤ (j : ℝ) by exact_mod_cast hj) hn'.le) hab x y
  change (Nat.card (Path x y) : ℝ) * ((i : ℝ) / n) ^ i.toNat * ((j : ℝ) / n) ^ j.toNat ≤ 1 at hw
  rw [pow_ratio hi hn', pow_ratio hj hn', mul_assoc, ← exp_add] at hw
  have he : n * binEntropy ((i : ℝ) / n) =
      -(i * log (i / n) + j * log (j / n)) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1 - (i : ℝ) / n = j / n from by linarith, negMulLog_def]
    field_simp
    ring
  change (Nat.card (Path x y) : ℝ) ≤ exp (n * binEntropy ((i : ℝ) / n))
  rw [he, exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact hw

end LPP.Path
