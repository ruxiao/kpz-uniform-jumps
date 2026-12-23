import JumpCylinderMixing
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory Filter Topology LPP LPP.LowerTail
namespace KpzJumpAudit

abbrev FieldΩ := Site → ℝ

def ExpMix (P : Measure FieldΩ) (z : ℕ → Site) (f g : FieldΩ → ℝ) : Prop :=
  Tendsto (fun n=>∫ ω,f ω*g (halfTurn (z n) ω) ∂P) atTop
    (𝓝 ((∫ ω,f ω ∂P)*(∫ ω,g ω ∂P)))

theorem mix_indicator (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℕ→Site) (hz : escapesFinite z)
    (E H : Set FieldΩ) (hE : MeasurableSet E) (hH : MeasurableSet H) (a b : ℝ) :
    ExpMix (iid μ) z (E.indicator (fun _=>a)) (H.indicator (fun _=>b)) := by
  unfold ExpMix
  rw [integral_indicator_const a hE,integral_indicator_const b hH]
  have he (n : ℕ) : (fun ω=>E.indicator (fun _=>a) ω * H.indicator (fun _=>b) (halfTurn (z n) ω)) =
      (E∩(halfTurn (z n) ⁻¹' H)).indicator (fun _=>a*b) := by
    funext ω
    by_cases h1 : ω∈E <;> by_cases h2 : halfTurn (z n) ω∈H <;> simp [h1,h2]
  have ht := (moving_halfTurn_event_mixing μ E H hE hH z hz).mul_const (a*b)
  rw [show (iid μ).real E * (iid μ).real H * (a*b)=
    (iid μ).real E • a * ((iid μ).real H • b) by simp [smul_eq_mul]; ring] at ht
  apply ht.congr
  intro n
  rw [he n,integral_indicator_const _ (hE.inter ((iid_halfTurn μ (z n)).measurable hH)),smul_eq_mul]

theorem simple_mul_turn_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f g : SimpleFunc FieldΩ ℝ) (x : Site) :
    Integrable (fun ω=>f ω*g (halfTurn x ω)) (iid μ) :=
  (f * g.comp (halfTurn x) (iid_halfTurn μ x).measurable).integrable_of_isFiniteMeasure

theorem simple_mix_add_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℕ→Site)
    (f g h : SimpleFunc FieldΩ ℝ) (hf : ExpMix (iid μ) z f h) (hg : ExpMix (iid μ) z g h) :
    ExpMix (iid μ) z (f+g : SimpleFunc FieldΩ ℝ) h := by
  unfold ExpMix at *
  have H := hf.add hg
  rw [←add_mul,←integral_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure] at H
  apply H.congr
  intro n
  change _ = ∫ ω,(f ω+g ω)*h (halfTurn (z n) ω) ∂iid μ
  simp_rw [add_mul]
  exact (integral_add (simple_mul_turn_integrable μ f h _) (simple_mul_turn_integrable μ g h _)).symm

theorem simple_mix_add_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℕ→Site)
    (f g h : SimpleFunc FieldΩ ℝ) (hg : ExpMix (iid μ) z f g) (hh : ExpMix (iid μ) z f h) :
    ExpMix (iid μ) z f (g+h : SimpleFunc FieldΩ ℝ) := by
  unfold ExpMix at *
  have H := hg.add hh
  rw [←mul_add,←integral_add g.integrable_of_isFiniteMeasure h.integrable_of_isFiniteMeasure] at H
  apply H.congr
  intro n
  change _ = ∫ ω,f ω*(g (halfTurn (z n) ω)+h (halfTurn (z n) ω)) ∂iid μ
  simp_rw [mul_add]
  exact (integral_add (simple_mul_turn_integrable μ f g _) (simple_mul_turn_integrable μ f h _)).symm

theorem moving_halfTurn_simple_mixing (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z : ℕ→Site) (hz : escapesFinite z) (f g : SimpleFunc FieldΩ ℝ) :
    ExpMix (iid μ) z f g := by
  induction f using SimpleFunc.induction with
  | const a hE =>
    induction g using SimpleFunc.induction with
    | const b hH =>
      have h (s : Set FieldΩ) (hs : MeasurableSet s) (c : ℝ) :
          ((SimpleFunc.piecewise s hs (SimpleFunc.const FieldΩ c) (SimpleFunc.const FieldΩ 0) : SimpleFunc FieldΩ ℝ) : FieldΩ→ℝ)
            = s.indicator (fun _=>c) := by
        funext ω
        by_cases hw : ω∈s <;> simp [SimpleFunc.piecewise_apply,hw]
      rw [h,h]
      apply mix_indicator μ z hz _ _ hE hH
    | add hdisj hg hh => exact simple_mix_add_right μ z _ _ _ hg hh
  | add hdisj hf hg => exact simple_mix_add_left μ z _ _ _ hf hg

#print axioms moving_halfTurn_simple_mixing
end KpzJumpAudit
