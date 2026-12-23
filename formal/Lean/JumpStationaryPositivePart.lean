import JumpUniformPositivePart

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem uniform_stationary_positive_part (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    let p := label uniformWeights (deriv (simplex uniformWeights) v)
    let q := price uniformWeights p
    ∃ a : ℝ, 0<a ∧ ∀ (ν : ProbabilityMeasure State) (B' : BusemannField),
      RecoveringLaw (iidLaw uniformWeights) ν → Represents uniformWeights p ν B' →
      ∀ (x : Site) (k : ℕ), 2≤k →
        a*Real.sqrt k ≤ ∫ s,max 0 (centered p q x (x+(k:ℤ)•((1,-1):Site)) s) ∂(ν:Measure State) := by
  let d := deriv (simplex uniformWeights) v
  let p := label uniformWeights d
  let q := price uniformWeights p
  have hp := mean_lt_label uniform_conditionB d
  obtain ⟨a,ha,H⟩ := uniform_diagonal_positive_part_compact hp (le_rfl : p≤p)
  obtain ⟨B,hM,hB,HB⟩ := H v hv (left_mem_Icc.mpr le_rfl)
  refine ⟨a,ha,?_⟩
  intro ν B' hν hrep x k hk
  have hc : v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights p) := by
    change v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights (label uniformWeights d))
    rw [slope_label uniform_conditionB]
    exact deriv_contact uniform_conditionB hv ((simplex_regular uniform_conditionB).1 _ hv)
  have hbe := hB.unique (hrep.limit hc) hv
  let y : Site := (k,-(k:ℤ))
  let X := fun ω => max 0 (B ω 0 y-(p-q)*k)
  let X' := fun ω => max 0 (B' ω 0 y-(p-q)*k)
  let Y := fun s => max 0 (centered p q 0 y s)
  have hf : Measurable X' := measurable_const.max (((measurable_pi_apply y).comp ((measurable_pi_apply (0:Site)).comp hrep.1)).sub measurable_const)
  have hg : Measurable Y := measurable_const.max (measurable_centered p q 0 y)
  have hA : X=ᵐ[iid uniformWeights]X' := hbe.mono fun ω hω => by dsimp [X,X']; rw [hω]
  have hw := hν.weights_preserving rfl
  have hstate : (fun s => X' (weights s))=ᵐ[(ν:Measure State)]Y := by
    filter_upwards [hrep.2.1] with s hs
    dsimp [X',Y,centered]
    rw [hs 0 y]
    congr 1
    simp [y]
    ring
  have H0 : (∫ ω,X ω ∂iid uniformWeights)=∫ s,Y s ∂(ν:Measure State) := by
    rw [integral_congr_ae hA,←hw.map_eq,integral_map hw.measurable.aemeasurable hf.aestronglyMeasurable,integral_congr_ae hstate]
  have htr : MeasurePreserving (shift x) (ν:Measure State) (ν:Measure State) :=
    ⟨(continuous_shift x).measurable,congrArg (fun μ : ProbabilityMeasure State=>(μ:Measure State)) (hν.stationary x)⟩
  have he : (fun s => max 0 (centered p q x (x+(k:ℤ)•((1,-1):Site)) s))=fun s=>Y (shift x s) := by
    funext s
    unfold Y centered
    rw [shift_increment,zero_add]
    have hy : (k:ℤ)•((1,-1):Site)=y := by ext <;> simp [y]
    rw [hy]
    congr 2 <;> abel
  rw [he,← integral_map htr.measurable.aemeasurable hg.aestronglyMeasurable,htr.map_eq,←H0]
  exact HB k hk

#print axioms uniform_stationary_positive_part
end KpzJumpAudit
