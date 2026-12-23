import JumpTubeScales
import JumpAgeWindow

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Landscape LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Group interval indices by the dyadic amplitude at their left endpoint
and by a regular slope grid of the corresponding spacing. Empty cells may
have an arbitrary representative and impose no geometric requirements. -/
structure TubeDyadicGroups {a b : ℝ} (c : ℝ) (m L : ℕ)
    {J : Type*} [Fintype J] (lo hi : J → Icc a b) where
  N : Fin (L+1) → ℕ
  S : ∀ t, Fin (N t) → Finset J
  d : ∀ t, Fin (N t) → Icc a b
  size : ∀ t, (N t : ℝ) ≤ (4*(b-a)/c+1)*2^L
  split : ∀ w : J → ℝ, ∑ j, w j = ∑ t, ∑ i, ∑ j ∈ S t i, w j
  band : ∀ t i, (S t i).Nonempty →
    2^t.val ≤ tubeA (d t i) m ∧ tubeA (d t i) m < 2*2^t.val
  near : ∀ t i, ∀ j ∈ S t i, |(lo j:ℝ)-d t i| ≤ c/tubeA (d t i) m ∧
    |(hi j:ℝ)-d t i| ≤ c/tubeA (d t i) m
  gap : ∀ t (i j : Fin (N t)), (S t i).Nonempty → (S t j).Nonempty →
    2 ≤ j.val-i.val → c/(8*2^t.val)*((j.val-i.val : ℕ):ℝ) ≤ (d t j:ℝ)-d t i
  representative : ∀ t i, (S t i).Nonempty → ∃ j ∈ S t i, lo j = d t i

private theorem tube_dyadic_level {L : ℕ} {x : ℝ} (hx : 1 ≤ x) (hL : x ≤ 2^L) :
    ∃ t : Fin (L+1), 2^t.val ≤ x ∧ x < 2*2^t.val := by
  let P := fun n : ℕ => (2:ℝ)^n ≤ x
  let t := Nat.findGreatest P L
  have ht : t ≤ L := Nat.findGreatest_le _
  refine ⟨⟨t, Nat.lt_succ_of_le ht⟩, Nat.findGreatest_spec (Nat.zero_le L)
    (show P 0 by simpa [P] using hx), ?_⟩
  change x < 2*2^t
  rcases ht.eq_or_lt with he | he
  · rw [he]
    exact hL.trans_lt (by linarith [show (0:ℝ) < 2^L by positivity])
  · rw [mul_comm, ← pow_succ]
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self t) he)

private theorem tube_cell_gap {c a u v : ℝ} {t i j : ℕ} (hc : 0 < c)
    (hu : u-a < ((i:ℝ)+1)*(c/(4*2^t))) (hv : (j:ℝ)*(c/(4*2^t)) ≤ v-a)
    (hij : 2 ≤ j-i) : c/(8*2^t)*((j-i:ℕ):ℝ) ≤ v-u := by
  have h : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
  have hw : 0 < c/(4*2^t) := by positivity
  rw [Nat.cast_sub (by omega : i ≤ j),
    show c/(8*2^t) = c/(4*2^t)/2 by ring]
  linarith only [hu, hv, mul_le_mul_of_nonneg_right h hw.le]

variable {a b c : ℝ} {m L : ℕ} {J : Type*} [Fintype J]

/-- The partition is independent of the weights and therefore works for
every realization of a counting functional. Disjointness of the input
intervals is not needed to construct the partition. -/
theorem tubeDyadicGroups_nonempty (lo hi : J → Icc a b) (hab : a ≤ b) (hc : 0 < c)
    (hord : ∀ j, lo j ≤ hi j) (hstep : ∀ j, (hi j:ℝ)-lo j ≤ c/(4*2^L))
    (hA : ∀ d : Icc a b, tubeA d m ≤ 2^L) :
    Nonempty (TubeDyadicGroups c m L lo hi) := by
  choose level hlevel using fun j => tube_dyadic_level (tubeA_one (lo j) m) (hA (lo j))
  let w := fun t : Fin (L+1) => c/(4*2^t.val)
  have hw (t) : 0 < w t := by unfold w; positivity
  let N := fun t => ⌊(b-a)/w t⌋₊ + 1
  have hidx (t) (j : J) : ⌊((lo j:ℝ)-a)/w t⌋₊ < N t :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub (lo j).2.2 le_rfl) (hw t).le))
  let idx := fun t j => (⟨⌊((lo j:ℝ)-a)/w t⌋₊, hidx t j⟩ : Fin (N t))
  let group := fun t => Finset.univ.filter fun j => level j = t
  let S := fun t (i : Fin (N t)) => (group t).filter fun j => idx t j = i
  let d := fun t i => if h : (S t i).Nonempty then lo (Classical.choose h) else ⟨a, le_rfl, hab⟩
  have hd (t i) (h : (S t i).Nonempty) : ∃ j ∈ S t i, lo j = d t i :=
    ⟨Classical.choose h, Classical.choose_spec h, by simp [d, h]⟩
  have hband (t i) (h : (S t i).Nonempty) :
      2^t.val ≤ tubeA (d t i) m ∧ tubeA (d t i) m < 2*2^t.val := by
    obtain ⟨j, hj, he⟩ := hd t i h
    have ht := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    simpa only [he, ht] using hlevel j
  have hs (t i j) (hj : j ∈ S t i) :
      (i.val:ℝ)*w t ≤ (lo j:ℝ)-a ∧ (lo j:ℝ)-a < ((i.val:ℝ)+1)*w t := by
    rw [← (Finset.mem_filter.mp hj).2]
    exact ⟨(le_div_iff₀ (hw t)).mp (Nat.floor_le
      (div_nonneg (sub_nonneg.mpr (lo j).2.1) (hw t).le)),
      (div_lt_iff₀ (hw t)).mp (Nat.lt_floor_add_one _)⟩
  have hs' (t i) (h : (S t i).Nonempty) :
      (i.val:ℝ)*w t ≤ (d t i:ℝ)-a ∧ (d t i:ℝ)-a < ((i.val:ℝ)+1)*w t := by
    obtain ⟨j, hj, he⟩ := hd t i h
    rw [← he]
    exact hs t i j hj

  refine ⟨⟨N, S, d, ?_, ?_, hband, ?_, ?_, hd⟩⟩
  · intro t
    have hf := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) (hw t).le)
    have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ t.2)
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (b-a)/w t + 1 := add_le_add hf le_rfl
      _ = (4*(b-a)/c)*2^t.val + 1 := by unfold w; field_simp
      _ ≤ (4*(b-a)/c)*2^L + 2^L :=
        add_le_add (mul_le_mul_of_nonneg_left hle
          (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) hc.le))
          (one_le_pow₀ (by norm_num))
      _ = _ := by ring
  · intro u
    calc
      _ = ∑ t, ∑ j ∈ group t, u j := (Finset.sum_fiberwise Finset.univ level u).symm
      _ = _ := Finset.sum_congr rfl fun t _ => (Finset.sum_fiberwise (group t) (idx t) u).symm
  · intro t i j hj
    have h₁ := hs t i j hj
    have h₂ := hs' t i ⟨j, hj⟩
    have h₃ : (lo j:ℝ) ≤ hi j := hord j
    have h₄ : (hi j:ℝ)-lo j ≤ w t := (hstep j).trans
      (div_le_div_of_nonneg_left hc.le (by positivity)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ t.2)) (by norm_num)))
    have h₅ : 2*w t ≤ c/tubeA (d t i) m := by
      rw [show 2*w t = c/(2*2^t.val) by unfold w; ring]
      exact div_le_div_of_nonneg_left hc.le (tubeA_pos _ _) (hband t i ⟨j, hj⟩).2.le
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃, h₄, h₅, hw t]
  · intro t i j hi' hj' hgap
    exact tube_cell_gap hc (hs' t i hi').2 (hs' t j hj').1 hgap

#print axioms tubeDyadicGroups_nonempty
end KpzJumpAudit.FiniteLPP
