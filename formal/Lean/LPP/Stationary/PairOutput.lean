module

public import LPP.Stationary.Permutation
public import LPP.Stationary.OutputSegment
public import LPP.Stationary.TravelBalance
import Mathlib.Tactic.Linarith

/-! # Applying the paired inequality to the actual row output -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace LPP.Stationary.Coupling

variable {m r : ℤ} {ω η : Environment} {p q : ℝ}

/-- Independence of the two-coordinate family from the weight to be exchanged. -/
theorem pair_congr {h W y W' y' : ℤ → ℝ} (r : ℤ)
    (hw : ∀ k < r-1, W k = W' k) (hy : ∀ k ≥ r, y k = y' k) :
    pair h W y r = pair h W' y' r := by
  have he (z : ℝ) (n : ℕ) :
      cascade h W (r-1) z n = cascade h W' (r-1) z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [cascade, cascade, ih, hw _ (by omega)]
  funext d k
  unfold pair
  split_ifs with hk
  · rw [hy _ (by omega)]
  · rfl
  · exact he _ _

/-- Rows strictly after the coupled row are identical. -/
theorem future_congr (s : ℕ) (i : ℤ) (h : ℤ → ℝ)
    (he : ∀ v : Site, v.2 < m → ω v = η v) :
    output (translate (0,m) ω) h s i = output (translate (0,m) η) h s i := by
  refine output_congr (fun x _ hx => he _ ?_) (fun _ _ => rfl)
  simp only [Prod.snd_add]
  omega


def line (p q : ℝ) (ω : Environment) (m : ℤ) (k : ℤ) := profile p q ω (k,m)

def coupledInput (p q : ℝ) (ω : Environment) (m r : ℤ) :=
  pair (line p q ω (m+1)) (fun k => ω (k,m)) (line p q ω m) r

def response (p q : ℝ) (ω : Environment) (m r : ℤ) (s : ℕ) (i : ℤ) (d : ℝ × ℝ) :=
  output (translate (0,m) ω) (coupledInput p q ω m r d) s i

theorem swap_input (hm : m < 0) (ho : Optimal p q ω)
    (ha : Optimal p q (permute (swapPerm m r) ω)) :
    line p q (permute (swapPerm m r) ω) (m+1) = line p q ω (m+1) ∧
    line p q (permute (swapPerm m r) ω) m r = line p q ω m r ∧
    coupledInput p q (permute (swapPerm m r) ω) m r = coupledInput p q ω m r := by
  have hp : line p q (permute (swapPerm m r) ω) (m+1) = line p q ω (m+1) :=
    previous_input ha ho fun v hv hv' => swap_fixed _ _ ω v hv' (Or.inl hv.ne')
  have hy (k : ℤ) (hk : r ≤ k) :
      line p q (permute (swapPerm m r) ω) m k = line p q ω m k := by
    apply profile_congr ha ho
    intro v hv hu
    have h := hv.1
    change k ≤ v.1 at h
    exact swap_fixed _ _ _ _ hu (Or.inr (by omega))
  refine ⟨hp,hy r le_rfl,?_⟩
  unfold coupledInput
  rw [hp]
  exact pair_congr r (fun k hk => swap_fixed _ _ ω (k,m) hm (Or.inr hk.ne)) hy

theorem swap_response (hm : m < 0) (ho : Optimal p q ω)
    (ha : Optimal p q (permute (swapPerm m r) ω)) (s : ℕ) (i : ℤ) :
    response p q (permute (swapPerm m r) ω) m r s i = response p q ω m r s i := by
  funext d
  unfold response
  rw [(swap_input hm ho ha).2.2]
  exact future_congr _ _ _ fun v hv => swap_fixed _ _ _ _ (hv.trans hm) (Or.inl hv.ne)

private theorem gap_max {x y a B : ℝ} (h : |x-y| ≤ B) :
    |max a x - max a y| ≤ B := by
  have hx := abs_le.mp h
  have hb := (abs_nonneg _).trans h
  rcases le_total a x with h1 | h1 <;> rcases le_total a y with h2 | h2 <;>
    simp only [max_eq_right, max_eq_left, h1, h2] <;> rw [abs_le] <;>
    constructor <;> linarith

theorem cascade_lip (h W : ℤ → ℝ) (l : ℤ) (n : ℕ) (z v : ℝ) :
    |cascade h W l z n - cascade h W l v n| ≤ |z-v| := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cascade, cascade, add_sub_add_right_eq_sub]
    exact gap_max ih

theorem pair_lip (h W y : ℤ → ℝ) (r k : ℤ) (d e : ℝ × ℝ) :
    |pair h W y r d k - pair h W y r e k| ≤ dist d e := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  unfold pair
  split_ifs with hk he
  · rw [sub_self, abs_zero]; exact (abs_nonneg _).trans (le_max_left _ _)
  · exact le_max_left _ _
  · refine (cascade_lip _ _ _ _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact le_max_right _ _

theorem response_lip (p q : ℝ) (ω : Environment) (m r : ℤ) (s : ℕ) (i : ℤ) :
    LipschitzWith 1 (response p q ω m r s i) := by
  refine LipschitzWith.of_dist_le_mul fun d e => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hs (u v : ℝ × ℝ) : response p q ω m r s i u - response p q ω m r s i v ≤
      dist u v := by
    rw [sub_le_iff_le_add']
    apply output_le_add_of_bound _ _ (A := dist v u) dist_nonneg
    · exact fun k _ => sub_le_iff_le_add'.mp (abs_le.mp (pair_lip (line p q ω (m+1)) (fun l => ω (l,m)) (line p q ω m) r k u v)).2
    · exact fun k _ => sub_le_iff_le_add'.mp (abs_le.mp (pair_lip (line p q ω (m+1)) (fun l => ω (l,m)) (line p q ω m) r k v u)).2
  exact ⟨hs d e,(hs e d).trans_eq (dist_comm e d)⟩

end LPP.Stationary.Coupling
