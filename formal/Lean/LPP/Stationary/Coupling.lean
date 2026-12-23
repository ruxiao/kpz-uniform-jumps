module

public import LPP.Stationary.Segments
public import LPP.Stationary.OriginsSegment
import Mathlib.Tactic.Linarith

/-!
# The coupled row and the cancellation of adjacent sides, p. 32

The profiles and weights have the unit correction removed. At the two
sites r and r−1 the curve coordinates (x,z) give adjusted heights x and
z−1. The two unadjusted weights used by the comparison are in [1,2].
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Stationary

def RowStep (h W y : ℤ → ℝ) : Prop :=
  ∀ k, y k = max (h k) (y (k+1)) + W k

theorem Optimal.rowStep {p q : ℝ} {ω : Environment} (ho : Optimal p q ω)
    (m : ℤ) (hm : m < 0) :
    RowStep (fun k => profile p q ω (k,m+1)) (fun k => ω (k,m))
      (fun k => profile p q ω (k,m)) := by
  intro k
  simpa only [east, north, add_comm (ω (k,m)), max_comm] using
    ho.recursion (x := (k,m)) hm

namespace Coupling

variable {h W y : ℤ → ℝ} {r k : ℤ}

def cascade (h W : ℤ → ℝ) (l : ℤ) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 => max (h (l - (n+1 : ℕ))) (cascade h W l z n) + W (l - (n+1 : ℕ))

def pair (h W y : ℤ → ℝ) (r : ℤ) (d : ℝ × ℝ) (k : ℤ) : ℝ :=
  if r < k then y (k-1) + 1 else if k = r then d.1
  else cascade h W (r-1) (d.2-1) (r-1-k).toNat

def bar (h y : ℤ → ℝ) (r : ℤ) := max (y r) (h (r-1))

theorem cascade_mono (h W : ℤ → ℝ) (l : ℤ) (n : ℕ) :
    Monotone fun z => cascade h W l z n := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => exact fun _ _ hz => add_le_add (max_le_max le_rfl (ih hz)) le_rfl

theorem pair_twoSites (h W y : ℤ → ℝ) (r : ℤ) : TwoSites (pair h W y r) r where
  atSite x z := by simp [pair]
  offSite {k} hk x f z := by simp [pair,hk]
  fixed {k} hk x z v := by simp [pair,hk]
  mono x k := by
    intro z v hz
    unfold pair
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact cascade_mono _ _ _ _ (sub_le_sub hz le_rfl)

@[simp] theorem pair_at (h W y : ℤ → ℝ) (r : ℤ) (d : ℝ × ℝ) :
    pair h W y r d r = d.1 := by simp [pair]

@[simp] theorem pair_prev (h W y : ℤ → ℝ) (r : ℤ) (d : ℝ × ℝ) :
    pair h W y r d (r-1) = d.2 - 1 := by simp [pair,cascade]

theorem pair_rec (d : ℝ × ℝ) (hk : k < r-1) :
    pair h W y r d k = max (h k) (pair h W y r d (k+1)) + W k := by
  have h1 : (r-1-k).toNat = (r-1-(k+1)).toNat + 1 := by omega
  have h2 : r-1-(((r-1-(k+1)).toNat+1 : ℕ) : ℤ) = k := by omega
  simp only [pair, ite_eq_right (show ¬r < k by omega), ite_eq_right (show k ≠ r by omega),
    ite_eq_right (show ¬r < k+1 by omega), ite_eq_right (show k+1 ≠ r by omega)]
  rw [h1, cascade, h2]

private theorem propagate {g f : ℤ → ℝ} {l : ℤ} (he : g l = f l)
    (hg : ∀ k < l, g k = max (h k) (g (k+1)) + W k)
    (hf : ∀ k < l, f k = max (h k) (f (k+1)) + W k)
    (hk : k ≤ l) : g k = f k := by
  have ea : ∀ n : ℕ, g (l-n) = f (l-n) := by
    intro n
    induction n with
    | zero => simpa using he
    | succ n ih =>
      have ht : l - (↑(n+1 : ℕ) : ℤ) < l := by omega
      rw [hg _ ht, hf _ ht, show l - (↑(n+1 : ℕ) : ℤ) + 1 = l-n by omega, ih]
  simpa only [show l - ((l-k).toNat : ℤ) = k by omega] using ea (l-k).toNat

theorem row_prev (hy : RowStep h W y) (r : ℤ) :
    y (r-1) + 1 = bar h y r + (W (r-1) + 1) := by
  rw [hy (r-1), sub_add_cancel, max_comm, bar, add_assoc]

theorem pair_flat (hy : RowStep h W y) (r : ℤ) (x : ℝ) :
    pair h W y r (x,bar h y r + (W (r-1)+1)) = segment y r x := by
  rw [← row_prev hy r]
  funext k
  rcases lt_trichotomy k r with hk | rfl | hk
  · simp only [segment, ite_eq_left hk]
    exact propagate (l := r-1) (h := h) (W := W)
      (by rw [pair_prev, add_sub_cancel_right])
      (fun _ hx => pair_rec _ hx) (fun j _ => hy j) (by omega)
  · simp [segment]
  · simp [pair, segment, hk, hk.not_gt, hk.ne']

/-- The vertical extension at r+1 is exactly the initial part of the
graph at r. The coordinate parametrization has unit speed on both sides. -/
theorem pair_join (h W y : ℤ → ℝ) (r : ℤ) (δ : ℝ) (hd : 0 ≤ δ) :
    pair h W y (r+1) (y r + 1,y r + 1 + δ) =
    pair h W y r (y r + δ, max (bar h y r) (y r + δ) + (W (r-1)+1)) := by
  let f := pair h W y (r+1) (y r + 1,y r + 1 + δ)
  let g := pair h W y r (y r + δ, max (bar h y r) (y r + δ) + (W (r-1)+1))
  have h0 : f r = y r + δ := by
    have ht := pair_prev h W y (r+1) (y r + 1,y r + 1 + δ)
    simp only [add_sub_cancel_right] at ht
    unfold f
    rw [ht]
    ring
  have he : f (r-1) = g (r-1) := by
    have hr : f (r-1) = max (h (r-1)) (f r) + W (r-1) := by
      simpa using (pair_rec (h := h) (W := W) (y := y) (r := r+1)
        (k := r-1) (y r+1,y r+1+δ) (by omega))
    unfold g
    rw [hr, h0, pair_prev]
    simp only [bar, max_comm (y r) (h (r-1)), max_assoc,
      max_eq_right (le_add_of_nonneg_right hd)]
    ring
  change f = g
  funext k
  rcases lt_trichotomy k r with hk | rfl | hk
  · exact propagate (h := h) (W := W) he (fun _ hx => pair_rec _ (by omega))
      (fun _ hx => pair_rec _ hx) (by omega)
  · rw [h0]
    simp [g]
  · rcases (show r+1 ≤ k by omega).eq_or_lt with rfl | hlt
    · simp [f, g, pair]
    · simp [f, g, pair, hk, hlt]

end Coupling

end LPP.Stationary
