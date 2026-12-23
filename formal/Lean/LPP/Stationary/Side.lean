module

public import LPP.Stationary.RowBalance
import Mathlib.Tactic.Linarith

/-! # The extra vertical sides and their expectations, p. 32 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary.Coupling

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r i j : ℤ} {ω : Environment}
  {p q C : ℝ} {φ : ℝ → ℝ} {s : ℕ}

def upright (p q : ℝ) (m r : ℤ) (s : ℕ) (i : ℤ) (ω : Environment) : ℝ → ℝ :=
  response p q ω m r s i ∘ Segments.up (line p q ω m (r-1)+1)

/-- Vertical side appended to segment r, using an independent weight
at column n of the unused row zero. -/
def extra (φ : ℝ → ℝ) (C p q : ℝ) (m r n : ℤ) (s : ℕ) (i j : ℤ) (ω : Environment) :=
  let a := line p q ω m (r-1) + 1
  travel φ C (upright p q m r s i ω) (upright p q m r s j ω) a (a+(ω (n,0)+1))

theorem measurable_line (p q : ℝ) (m k : ℤ) : Measurable (fun ω => line p q ω m k) :=
  measurable_profile p q (k,m)

theorem measurable_cascade {α : Type*} [MeasurableSpace α]
    {h W : α → ℤ → ℝ} {z : α → ℝ} (hh : ∀ k, Measurable (fun a => h a k))
    (hw : ∀ k, Measurable (fun a => W a k)) (hz : Measurable z) (l : ℤ) (n : ℕ) :
    Measurable (fun a => cascade (h a) (W a) l (z a) n) := by
  induction n with
  | zero => exact hz
  | succ n ih => exact ((hh _).max ih).add (hw _)

theorem measurable_upright (p q : ℝ) (m r : ℤ) (s : ℕ) (i : ℤ) :
    Measurable (Function.uncurry (upright p q m r s i)) := by
  unfold Function.uncurry upright Function.comp response
  apply measurable_output_comp
  · unfold translate; fun_prop
  apply Measurable.of_eval
  intro k
  unfold coupledInput pair
  split_ifs
  · exact ((measurable_line p q m (k-1)).comp measurable_fst).add measurable_const
  · exact ((measurable_line p q m (r-1)).comp measurable_fst).add measurable_const
  · exact measurable_cascade
      (h := fun x : Environment × ℝ => line p q x.1 (m+1))
      (W := fun x k => x.1 (k,m)) (z := fun x => x.2 - 1)
      (fun l => (measurable_line p q _ l).comp measurable_fst)
      (fun l => (measurable_pi_apply (l,m)).comp measurable_fst)
      (measurable_snd.sub measurable_const) (r-1) (r-1-k).toNat

theorem upright_lip (p q : ℝ) (m r : ℤ) (s : ℕ) (i : ℤ) (ω : Environment) :
    LipschitzWith 1 (upright p q m r s i ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  unfold upright Function.comp
  refine ((response_lip p q ω m r s i).dist_le_mul _ _).trans ?_
  simp [Segments.up,Prod.dist_eq]

theorem upright_mono (p q : ℝ) (m r : ℤ) (s : ℕ) (i : ℤ) (ω : Environment) :
    Monotone (upright p q m r s i ω) := by
  intro x y hxy
  let d := Segments.up (line p q ω m (r-1)+1) x
  let e := Segments.up (line p q ω m (r-1)+1) y
  have h : TwoSites (coupledInput p q ω m r) r := pair_twoSites _ _ _ _
  unfold upright Function.comp response
  refine (output_le_add_of_bound _ _ (A := dist e d) (B := 0) le_rfl ?_ ?_).trans_eq (add_zero _)
  · exact fun k _ => (h.mono _ k hxy).trans_eq (add_zero _).symm
  · intro k _
    exact sub_le_iff_le_add'.mp (abs_le.mp (pair_lip (line p q ω (m+1))
      (fun k => ω (k,m)) (line p q ω m) r k e d)).2

theorem integrable_extra (hμ : ConditionB μ)
    (hφ : Continuous φ) (hmon : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (p q : ℝ) (m r n : ℤ) (s : ℕ) (i j : ℤ) :
    Integrable (extra φ C p q m r n s i j) (iid μ) := by
  let a := fun ω => line p q ω m (r-1) + 1
  let b := fun ω => a ω + (ω (n,0)+1)
  have ha : Measurable a := (measurable_line p q m _).add measurable_const
  have hb' : Measurable b := ha.add ((measurable_pi_apply (n,0)).add measurable_const)
  have hc (k : ℤ) (ω : Environment) := (upright_lip p q m r s k ω).continuous
  have hu := measurable_upright p q m r s
  have hmeas := measurable_travel hφ hb (hc i) (hc j) (hu i) (hu j) ha hb'
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2*C*2) ?_
  filter_upwards [hμ.ae_weights] with ω hw
  have ha' : a ω ≤ b ω := le_add_of_nonneg_right (by linarith [(hw (n,0)).1])
  rw [Real.norm_eq_abs]
  refine (abs_travel_le hφ hmon hb (hc i ω) (hc j ω)
    (upright_mono p q m r s i ω) (upright_mono p q m r s j ω) ha').trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hb 0)))
  have hl := (upright_lip p q m r s j ω).dist_le_mul (b ω) (a ω)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr ha')] at hl
  refine ((le_abs_self _).trans hl).trans ?_
  unfold b
  linarith [(hw (n,0)).2]

end LPP.Stationary.Coupling
