import JumpActualL1
noncomputable section
open MeasureTheory Set Filter Topology Real LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
namespace KpzJumpAudit

def passageError (B : BusemannField) (x y z : Site) (ω : Environment) : ℝ :=
    passageTo ω x z-passageTo ω y z-B ω x y

theorem passageTo_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (x z : Site) : Integrable (fun ω=>passageTo ω x z) (iid μ) := by
  by_cases h : x≤z
  · simpa [passageTo,h] using hμ.integrable_passage h
  · simp [passageTo,h]

theorem error_integrable {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν) (p : ℝ) (B : BusemannField)
    (hB : Represents μ p ν B) (hi : ∀ x,Integrable (fromZero x) (ν : Measure State))
    (x y z : Site) : Integrable (passageError B x y z) (iid μ) := by
  have hBm : Measurable (fun ω=>B ω x y) :=
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hB.1)
  have hiG : Integrable (fun s=>increment s x y) (ν : Measure State) := by
    refine ((hi y).sub (hi x)).congr (ae_of_all _ fun s=>?_)
    change fromZero y s-fromZero x s=increment s x y
    unfold fromZero increment
    ring
  have hiB : Integrable (fun ω=>B ω x y) (iid μ) := by
    apply ((hν.weights_preserving rfl).integrable_comp hBm.aestronglyMeasurable).mp
    apply hiG.congr
    filter_upwards [hB.2.1] with s hs
    exact (hs x y).symm
  exact ((passageTo_integrable μ hμ x z).sub (passageTo_integrable μ hμ y z)).sub hiB

theorem error_measurable (B : BusemannField) (hB : Measurable B) (x y z : Site) :
    Measurable (passageError B x y z) := by
  exact ((passageTo_measurable x z).sub (passageTo_measurable y z)).sub
    ((measurable_pi_apply y).comp ((measurable_pi_apply x).comp hB))

theorem error_add_ae {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hν : RecoveringLaw (iidLaw μ) ν) (p : ℝ) (B : BusemannField) (hB : Represents μ p ν B)
    (x y w z : Site) :
    ∀ᵐ ω ∂iid μ, passageError B x w z ω=passageError B x y z ω+passageError B y w z ω := by
  have H : ∀ᵐ s ∂(ν : Measure State), passageError B x w z (weights s)=
      passageError B x y z (weights s)+passageError B y w z (weights s) := by
    filter_upwards [hB.2.1] with s hs
    unfold passageError
    rw [hs,hs,hs,←increment_add]
    ring
  rw [←(hν.weights_preserving rfl).map_eq]
  exact (ae_map_iff (hν.weights_preserving rfl).measurable.aemeasurable
    (measurableSet_eq_fun (error_measurable B hB.1 x w z)
      ((error_measurable B hB.1 x y z).add (error_measurable B hB.1 y w z)))).mpr H

theorem error_antisymm_ae {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hν : RecoveringLaw (iidLaw μ) ν) (p : ℝ) (B : BusemannField) (hB : Represents μ p ν B)
    (x y z : Site) :
    ∀ᵐ ω ∂iid μ, passageError B x y z ω= -passageError B y x z ω := by
  have H : ∀ᵐ s ∂(ν : Measure State), passageError B x y z (weights s)=
      -passageError B y x z (weights s) := by
    filter_upwards [hB.2.1] with s hs
    unfold passageError
    rw [hs,hs]
    unfold increment
    ring
  rw [←(hν.weights_preserving rfl).map_eq]
  exact (ae_map_iff (hν.weights_preserving rfl).measurable.aemeasurable
    (measurableSet_eq_fun (error_measurable B hB.1 x y z) (error_measurable B hB.1 y x z).neg)).mpr H

theorem error_L1_add {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν) (p : ℝ) (B : BusemannField)
    (hB : Represents μ p ν B) (hi : ∀ x,Integrable (fromZero x) (ν : Measure State))
    (x y w : Site) (z : ℕ→Site)
    (h1 : Tendsto (fun n=>∫ ω,|passageError B x y (z n) ω| ∂iid μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n=>∫ ω,|passageError B y w (z n) ω| ∂iid μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ ω,|passageError B x w (z n) ω| ∂iid μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h1.add h2) (Eventually.of_forall fun n=>integral_nonneg fun ω=>abs_nonneg _) ?_
  apply Eventually.of_forall
  intro n
  have hi1 := (error_integrable μ hμ hν p B hB hi x y (z n)).abs
  have hi2 := (error_integrable μ hμ hν p B hB hi y w (z n)).abs
  have hi3 := (error_integrable μ hμ hν p B hB hi x w (z n)).abs
  have H := integral_mono_ae hi3 (hi1.add hi2) (by
    filter_upwards [error_add_ae μ hν p B hB x y w (z n)] with ω hω
    rw [hω]
    exact abs_add_le _ _)
  change _≤∫ ω,|passageError B x y (z n) ω|+|passageError B y w (z n) ω| ∂iid μ at H
  rw [integral_add hi1 hi2] at H
  exact H

theorem error_L1_path {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν) (p : ℝ) (B : BusemannField)
    (hB : Represents μ p ν B) (hi : ∀ x,Integrable (fromZero x) (ν : Measure State))
    (v : ℝ) (hv : v∈simplexContacts μ (LPP.Shape.slope μ p)) (hp : (∫ t,t ∂μ)<p)
    (z : ℕ→Site) (hz : InDirection v z) {x y : Site} (path : LPP.Path x y) :
    Tendsto (fun n=>∫ ω,|passageError B x y (z n) ω| ∂iid μ) atTop (𝓝 0) := by
  induction path with
  |nil x =>
    have he : ∀ᵐ ω ∂iid μ,B ω x x=0 := by
      filter_upwards [hB.2.2.2] with ω H
      have H' := H v hv x x z hz
      simp only [sub_self] at H'
      exact tendsto_nhds_unique H' tendsto_const_nhds
    have H (n:ℕ) : (∫ ω,|passageError B x x (z n) ω| ∂iid μ)=0 := by
      rw [←integral_zero (μ:=iid μ) (G:=ℝ)]
      apply integral_congr_ae
      filter_upwards [he] with ω hω
      simp [passageError,hω]
    simp_rw [H]
    exact tendsto_const_nhds
  |@cons x u y e path ih =>
    apply error_L1_add μ hμ hν p B hB hi x u y z _ ih
    rcases e with rfl|rfl
    · exact actual_edge_L1 μ hμ p v hp hv hν hi hB true x z hz
    · exact actual_edge_L1 μ hμ p v hp hv hν hi hB false x z hz

/-- The complete L1 form of (15.1), all starting pairs, for an actual
ConditionB recovering field. Any deterministic sequence in the given
contact direction is permitted. -/
theorem actual_all_pairs_L1 {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν) (p : ℝ) (B : BusemannField)
    (hB : Represents μ p ν B) (hi : ∀ x,Integrable (fromZero x) (ν : Measure State))
    (v : ℝ) (hv : v∈simplexContacts μ (LPP.Shape.slope μ p)) (hp : (∫ t,t ∂μ)<p)
    (z : ℕ→Site) (hz : InDirection v z) (x y : Site) :
    Tendsto (fun n=>∫ ω,|passageError B x y (z n) ω| ∂iid μ) atTop (𝓝 0) := by
  let w : Site := (max x.1 y.1,max x.2 y.2)
  have hx : x≤w := ⟨le_max_left _ _,le_max_left _ _⟩
  have hy : y≤w := ⟨le_max_right _ _,le_max_right _ _⟩
  obtain ⟨px⟩ := LPP.Path.nonempty_iff.mpr hx
  obtain ⟨py⟩ := LPP.Path.nonempty_iff.mpr hy
  have h1 := error_L1_path μ hμ hν p B hB hi v hv hp z hz px
  have h2 := error_L1_path μ hμ hν p B hB hi v hv hp z hz py
  have h2' : Tendsto (fun n=>∫ ω,|passageError B w y (z n) ω| ∂iid μ) atTop (𝓝 0) := by
    apply h2.congr
    intro n
    apply integral_congr_ae
    filter_upwards [error_antisymm_ae μ hν p B hB w y (z n)] with ω H
    rw [H,abs_neg]
  exact error_L1_add μ hμ hν p B hB hi x w y z h1 h2'

theorem uniform_all_pairs_L1 (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      ∀ (x y : Site) (z : ℕ→Site),InDirection v z →
        Tendsto (fun n=>∫ ω,|passageError B x y (z n) ω| ∂iid uniformWeights) atTop (𝓝 0) := by
  let d := deriv (simplex uniformWeights) v
  let p := label uniformWeights d
  have hp := mean_lt_label uniform_conditionB d
  have hcontact : v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights p) := by
    change v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights (label uniformWeights d))
    rw [slope_label uniform_conditionB]
    exact deriv_contact uniform_conditionB hv ((simplex_regular uniform_conditionB).1 _ hv)
  obtain ⟨C,hC,H⟩ := directional_field uniform_conditionB hp le_rfl
  obtain ⟨ν,B,hν,hh,hi,he,hs,hcl,hrep,hm⟩ := H p (left_mem_Icc.mpr le_rfl)
  refine ⟨B,hrep.1,hrep.limit hcontact,?_⟩
  intro x y z hz
  exact actual_all_pairs_L1 uniformWeights uniform_conditionB hν p B hrep hi v hcontact hp z hz x y

#print axioms uniform_all_pairs_L1
end KpzJumpAudit
