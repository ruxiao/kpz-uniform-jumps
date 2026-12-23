module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantiles and the exponential estimate (3.19), pp. 45–46

The scalar argument uses the squaring inequality for the tail. Once the tail is
small at one threshold, induction on an upper bound for the normalized argument
gives an exponential estimate at every real argument.
-/

@[expose] public section
noncomputable section
open Filter Topology Set

namespace LPP.Tube

variable {f : ℝ → ℝ} {a η B t₀ z C T : ℝ}

/-- A positive tail level can be attained by raising the threshold. -/
theorem exists_tail_level (hc : Continuous f) (ht : Tendsto f atTop (𝓝 0))
    (hη : 0 < η) (ha : η ≤ f a) :
    ∃ h : ℝ, a ≤ h ∧ f h = η := by
  obtain ⟨b, hab, hb⟩ :=
    ((eventually_ge_atTop a).and (ht.eventually (gt_mem_nhds hη))).exists
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc' hab hc.continuousOn
    (show η ∈ Icc (f b) (f a) from ⟨hb.le, ha⟩)
  exact ⟨h, hh.1, he⟩

/-- Either the tail at `4B` is already small, or one of two consecutive
thresholds has appreciable mass and loses at least half of it on dilation. -/
theorem quantile_dichotomy (hB : 0 < B) (hf : Antitone f) (hc : Continuous f)
    (ht : Tendsto f atTop (𝓝 0)) (hsq : ∀ x : ℝ, 0 ≤ x → f (2 * x + B) ≤ f x ^ 2) :
    f (4 * B) ≤ 1 / 100 ∨
      ∃ h : ℝ, 4 * B ≤ h ∧ f h ∈ Icc (1 / 200) (1 / 100) ∧ f (3 * h / 2) ≤ f h / 2 := by
  by_cases h : f (4 * B) ≤ 1 / 100
  · exact .inl h
  right
  obtain ⟨x, hx, he⟩ := exists_tail_level hc ht (by norm_num : (0 : ℝ) < 1 / 100)
    (le_of_not_ge h)
  by_cases hd : f (3 * x / 2) ≤ f x / 2
  · exact ⟨x, hx, by rw [he]; constructor <;> norm_num, hd⟩
  have hm : f (3 * x / 2) ≤ f x := hf (by linarith)
  have h₂ : f (3 * (3 * x / 2) / 2) ≤ f x ^ 2 :=
    (hf (by linarith : 2 * x + B ≤ 3 * (3 * x / 2) / 2)).trans (hsq x (by linarith))
  rw [he] at h₂
  exact ⟨3 * x / 2, by linarith, ⟨by linarith, by linarith⟩, by linarith⟩

private theorem quantile_exp_aux (hB : 0 < B) (hf : Antitone f)
    (hn : ∀ x, 0 ≤ f x) (hsq : ∀ x : ℝ, 0 ≤ x → f (2 * x + B) ≤ f x ^ 2)
    (ht₀ : 4 * B ≤ t₀) (hp : f t₀ ≤ 1 / 100) (n : ℕ) :
    ∀ u : ℝ, 1 ≤ u → u ≤ n → f (u * t₀) ≤ Real.exp (-(u + 1) / 8) := by
  have hpos : 0 < t₀ := by linarith
  induction n with
  | zero =>
    intro u hu hn
    rw [Nat.cast_zero] at hn
    linarith
  | succ n ih =>
    intro u hu hub
    by_cases h : u ≤ 3
    · refine (hf (le_mul_of_one_le_left hpos.le hu)).trans (hp.trans ?_)
      exact (show (1 : ℝ) / 100 ≤ -(u + 1) / 8 + 1 by linarith).trans
        (Real.add_one_le_exp _)
    let v := (u - 1) / 2
    have hv : 1 ≤ v := by unfold v; linarith
    have hvn : v ≤ n := by
      rw [Nat.cast_succ] at hub
      unfold v
      linarith
    have hstep : 2 * (v * t₀) + B ≤ u * t₀ := by unfold v; linarith
    refine (hf hstep).trans ((hsq (v * t₀) (mul_nonneg (by linarith) hpos.le)).trans ?_)
    refine (pow_le_pow_left₀ (hn _) (ih v hv hvn) 2).trans_eq ?_
    rw [sq, ← Real.exp_add]
    unfold v
    congr 1
    ring

/-- The normalized bound has absolute prefactor `2` and rate `1/8`. -/
theorem quantile_exp_tail (hB : 0 < B) (hf : Antitone f)
    (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1)
    (hsq : ∀ x : ℝ, 0 ≤ x → f (2 * x + B) ≤ f x ^ 2)
    (ht₀ : 4 * B ≤ t₀) (hp : f t₀ ≤ 1 / 100) (_hz : 0 ≤ z) :
    f (z * t₀) ≤ 2 * Real.exp (-z / 8) := by
  rcases le_total z 1 with h | h
  · exact (hu _).trans (by linarith [Real.add_one_le_exp (-z / 8)])
  obtain ⟨n, hnz⟩ := exists_nat_gt z
  refine (quantile_exp_aux hB hf hn hsq ht₀ hp n z h hnz.le).trans ?_
  have he : Real.exp (-(z + 1) / 8) ≤ Real.exp (-z / 8) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_pos (-z / 8)]

/-- Uniform rescaling, for example with `T = √D * A` in (3.19). -/
theorem quantile_exp_scale (hB : 0 < B) (hf : Antitone f)
    (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1)
    (hsq : ∀ x : ℝ, 0 ≤ x → f (2 * x + B) ≤ f x ^ 2)
    (ht₀ : 4 * B ≤ t₀) (hp : f t₀ ≤ 1 / 100)
    (hC : 0 < C) (ht : t₀ ≤ C * T) (hz : 0 ≤ z) :
    f (z * T) ≤ 2 * Real.exp (-(1 / (8 * C)) * z) := by
  have hz' := div_nonneg hz hC.le
  have he : z / C * t₀ ≤ z * T := by
    refine (mul_le_mul_of_nonneg_left ht hz').trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  refine (hf he).trans ((quantile_exp_tail hB hf hn hu hsq ht₀ hp hz').trans_eq ?_)
  rw [show -(z / C) / 8 = -(1 / (8 * C)) * z by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring]

/-- To prove (3.19) it suffices to bound thresholds at which the drop in
`quantile_dichotomy` occurs. -/
theorem quantile_exp_of_drop_bound (hB : 0 < B) (hf : Antitone f) (hc : Continuous f)
    (ht : Tendsto f atTop (𝓝 0)) (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1)
    (hsq : ∀ x : ℝ, 0 ≤ x → f (2 * x + B) ≤ f x ^ 2)
    (hC : 0 < C) (h₀ : 4 * B ≤ C * T)
    (hd : ∀ h : ℝ, 4 * B ≤ h → f h ∈ Icc (1 / 200) (1 / 100) →
      f (3 * h / 2) ≤ f h / 2 → h ≤ C * T) (hz : 0 ≤ z) :
    f (z * T) ≤ 2 * Real.exp (-(1 / (8 * C)) * z) := by
  rcases quantile_dichotomy hB hf hc ht hsq with he | ⟨h, hh, hp, hdrop⟩
  · exact quantile_exp_scale hB hf hn hu hsq le_rfl he hC h₀ hz
  · exact quantile_exp_scale hB hf hn hu hsq hh hp.2 hC (hd h hh hp hdrop) hz

end LPP.Tube
