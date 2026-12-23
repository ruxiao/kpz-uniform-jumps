import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
open Classical MeasureTheory Set Filter Topology
namespace KpzJumpAudit

def positiveTest (x : ℝ) : ℝ := if 0<x then 1 else 0

theorem positiveTest_measurable : Measurable positiveTest := by
  exact measurable_const.piecewise (measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_id (α:=ℝ))) measurable_const

theorem positiveTest_abs_le (x : ℝ) : |positiveTest x|≤1 := by
  unfold positiveTest
  split <;> simp

theorem positiveTest_tendsto {f : ℕ→ℝ} {a : ℝ} (ha : a≠0)
    (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n=>positiveTest (f n)) atTop (𝓝 (positiveTest a)) := by
  rcases lt_or_gt_of_ne ha with h | h
  · have H : ∀ᶠ n in atTop,f n<0 := hf.eventually (eventually_lt_nhds h)
    apply tendsto_const_nhds.congr'
    exact H.mono fun n hn=>by simp [positiveTest,not_lt_of_ge h.le,not_lt_of_ge hn.le]
  · have H : ∀ᶠ n in atTop,0<f n := hf.eventually (eventually_gt_nhds h)
    apply tendsto_const_nhds.congr'
    exact H.mono fun n hn=>by simp [positiveTest,h,hn]

theorem positiveTest_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℕ→Ω→ℝ} {A : Ω→ℝ}
    (hY : ∀ n,Measurable (Y n)) (hP : TendstoInMeasure P Y atTop A)
    (hA : P {ω | A ω=0}=0) :
    TendstoInMeasure P (fun n ω=>positiveTest (Y n ω)) atTop (fun ω=>positiveTest (A ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n=>(positiveTest_measurable.comp (hY n)).aestronglyMeasurable)).2
  intro ks hks
  obtain ⟨ss,hss,H⟩ := (hP.comp hks.tendsto_atTop).exists_seq_tendsto_ae
  have hNZ : ∀ᵐ ω ∂P,A ω≠0 := by rw [ae_iff]; simpa using hA
  refine ⟨ss,hss,?_⟩
  filter_upwards [H,hNZ] with ω hL hnz
  exact positiveTest_tendsto hnz hL

/-- Fixed law of the Busemann source difference allows the exceptional
price set to be removed before integrating stop-loss differences. -/
theorem ae_price_no_tie {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (X : Ω→ℝ) (hX : Measurable X) :
    ∀ᵐ s : ℝ ∂volume,P {ω | s+X ω=0}=0 := by
  have hc := Measure.countable_meas_level_set_pos (μ:=P) (hX.neg)
  apply ae_iff.2
  apply measure_mono_null _ (hc.measure_zero volume)
  intro s hs
  change 0<P {ω | -X ω=s}
  have hset : {ω | s+X ω=0}={ω | -X ω=s} := by
    ext ω
    change (s+X ω=0) ↔ (-X ω=s)
    constructor <;> intro h <;> linarith
  rw [←hset]
  exact bot_lt_iff_ne_bot.mpr hs

#print axioms positiveTest_tendstoInMeasure
#print axioms ae_price_no_tie
end KpzJumpAudit
