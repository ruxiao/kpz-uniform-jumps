module

public import LPP.Stationary.Side
import Mathlib.Tactic.Linarith

/-! # The expectation of an extra segment is independent of the spare site -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary.Coupling

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r i j : ℤ} {ω : Environment}
  {p q C : ℝ} {φ : ℝ → ℝ} {s : ℕ}

theorem extra_nonneg (hb : ∀ x, |φ x| ≤ C) (hw : ∀ x, ω x ∈ Icc (0 : ℝ) 1)
    (n : ℤ) : 0 ≤ extra φ C p q m r n s i j ω := by
  apply travel_nonneg hb
  exact le_add_of_nonneg_right (by linarith [(hw (n,0)).1])

theorem extra_last (hφ : Continuous φ) (hmon : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hw : ∀ x, ω x ∈ Icc (0 : ℝ) 1) (p q : ℝ) (m n : ℤ) (s : ℕ) (i j : ℤ) :
    extra φ C p q m j n s i j ω = 0 := by
  have he (x y : ℝ) : upright p q m j s j ω x = upright p q m j s j ω y := by
    simp only [upright, Function.comp_apply, response]
    apply output_congr (fun _ _ _ => rfl)
    intro k hk
    rcases hk.eq_or_lt with rfl | hh
    · simp [coupledInput, Segments.up]
    · simp [coupledInput, pair, hh]
  have hv := abs_travel_le hφ hmon hb (upright_lip p q m j s i ω).continuous
    (upright_lip p q m j s j ω).continuous (upright_mono p q m j s i ω)
    (upright_mono p q m j s j ω)
    (le_add_of_nonneg_right (a := line p q ω m (j-1)+1)
      (show 0 ≤ ω (n,0)+1 by linarith [(hw (n,0)).1]))
  rw [he _ (line p q ω m (j-1)+1), sub_self, mul_zero] at hv
  exact abs_nonpos_iff.mp hv

theorem integral_permute (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (e : Equiv.Perm Site) {f : Environment → ℝ} (hf : Integrable f (iid μ)) :
    (∫ ω, f (permute e ω) ∂iid μ) = ∫ ω, f ω ∂iid μ := by
  have hp := iid_permute μ e
  have he := integral_map (μ := iid μ) (f := f) hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at he
  exact he.symm

theorem extra_independent (hμ : ConditionB μ) (hp : (∫ z, z ∂μ) < p)
    (hφ : Continuous φ) (hmon : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hm : m < 0) (r n n' : ℤ) (s : ℕ) (i j : ℤ) :
    (∫ ω, extra φ C p (Shape.price μ p) m r n s i j ω ∂iid μ) =
      ∫ ω, extra φ C p (Shape.price μ p) m r n' s i j ω ∂iid μ := by
  let e := Equiv.swap ((n,0) : Site) (n',0)
  let q := Shape.price μ p
  rw [← integral_permute μ e (integrable_extra hμ hφ hmon hb p q m r n s i j)]
  apply integral_congr_ae
  filter_upwards [ae_optimal hμ hp,
    (iid_permute μ e).quasiMeasurePreserving.ae (ae_optimal hμ hp)] with ω ho ha
  have he (v : Site) (hv : v.2 < 0) : permute e ω v = ω v := by
    have hx (l : ℤ) : v ≠ (l,0) := by rintro rfl; exact lt_irrefl _ hv
    exact congrArg ω (Equiv.swap_apply_of_ne_of_ne (hx n) (hx n'))
  have hl (k : ℤ) : line p q (permute e ω) k = line p q ω k :=
    funext fun _ => profile_congr ha ho (fun v _ => he v)
  have hw : (fun k => permute e ω (k,m)) = fun k => ω (k,m) := funext fun _ => he _ hm
  have hd (k : ℤ) : response p q (permute e ω) m r s k = response p q ω m r s k := by
    funext d
    unfold response coupledInput
    rw [hl, hl, hw]
    exact future_congr _ _ _ (fun v hv => he v (hv.trans hm))
  have hs : permute e ω (n,0) = ω (n',0) := by simp [permute, e]
  change extra φ C p q m r n s i j (permute e ω) = extra φ C p q m r n' s i j ω
  simp only [extra, upright, hd, hl, hs]

end LPP.Stationary.Coupling
