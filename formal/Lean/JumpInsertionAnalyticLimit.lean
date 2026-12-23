import JumpInsertionJointLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem leftGain_tendsto {a : ℕ→ℝ} {b : ℝ} (hb : b≠0) (h : Tendsto a atTop (𝓝 b))
    (q u : ℝ) :
    Tendsto (fun n=>leftInsertionGain q (a n) u) atTop (𝓝 (leftInsertionGain q b u)) := by
  rcases lt_or_gt_of_ne hb with hneg|hpos
  · have h1 := (tendsto_const_nhds (x:=(0:ℝ))).max ((tendsto_const_nhds (x:=u-q)).add h)
    rw [leftInsertionGain,if_pos hneg.le]
    apply h1.congr'
    filter_upwards [h.eventually (eventually_lt_nhds hneg)] with n hn
    exact (if_pos hn.le).symm
  · rw [leftInsertionGain,if_neg (not_le_of_gt hpos)]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.eventually (eventually_gt_nhds hpos)] with n hn
    exact (if_neg (not_le_of_gt hn)).symm

theorem leftGain_tendsto_expectation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ u ∂μ,u≤1) (Y : ℕ→Ω→ℝ) (X : Ω→ℝ)
    (hm : ∀ n,Measurable (Y n)) (hX : ∀ᵐ ω ∂P,X ω≠0 ∧
      Tendsto (fun n=>Y n ω) atTop (𝓝 (X ω))) (q : ℝ) :
    Tendsto (fun n=>∫ w : Ω×ℝ,leftInsertionGain q (Y n w.1) w.2 ∂P.prod μ)
      atTop (𝓝 (∫ w : Ω×ℝ,leftInsertionGain q (X w.1) w.2 ∂P.prod μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _=>max 0 (1-q))
  · intro n
    exact ((leftInsertionGain_measurable q).comp ((hm n).comp measurable_fst |>.prodMk measurable_snd)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    have H : ∀ᵐ w : Ω×ℝ ∂P.prod μ,w.2≤1 := measurePreserving_snd.quasiMeasurePreserving.ae hμ
    filter_upwards [H] with w hw
    have H := leftInsertionGain_bound q (Y n w.1) w.2 hw
    rw [Real.norm_eq_abs,abs_of_nonneg H.1]
    exact H.2
  · have H : ∀ᵐ w : Ω×ℝ ∂P.prod μ,X w.1≠0 ∧
      Tendsto (fun n=>Y n w.1) atTop (𝓝 (X w.1)) := measurePreserving_fst.quasiMeasurePreserving.ae hX
    exact H.mono fun w hw=>leftGain_tendsto hw.1 hw.2 q w.2

theorem stopLoss_L1_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (Y : ℕ→Ω→ℝ) (X : Ω→ℝ) (hi : ∀ n,Integrable (Y n) P) (hX : Integrable X P)
    (h : Tendsto (fun n=>∫ ω,|Y n ω-X ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ ω,max 0 (Y n ω) ∂P) atTop (𝓝 (∫ ω,max 0 (X ω) ∂P)) := by
  have hin (n : ℕ) : Integrable (fun ω=>max 0 (Y n ω)) P := by simpa only [max_comm] using (hi n).pos_part
  have hix : Integrable (fun ω=>max 0 (X ω)) P := by simpa only [max_comm] using hX.pos_part
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [h.eventually (eventually_lt_nhds hε)] with n hn
  rw [Real.dist_eq,←integral_sub (hin n) hix]
  apply (abs_integral_le_integral_abs.trans ?_).trans_lt hn
  apply integral_mono ((hin n).sub hix).abs ((hi n).sub hX).abs
  intro ω
  change |max 0 (Y n ω)-max 0 (X ω)|≤|Y n ω-X ω|
  simpa using abs_max_sub_max_le_max (0:ℝ) (Y n ω) 0 (X ω)

#print axioms leftGain_tendsto_expectation
#print axioms stopLoss_L1_tendsto
end KpzJumpAudit
