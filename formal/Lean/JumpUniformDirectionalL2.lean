import JumpUniformMarginLimits
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
open scoped ENNReal
namespace KpzJumpAudit

theorem stationary_axis_L2 (ν : ProbabilityMeasure State) (p q K : ℝ)
    (H : ∀ x u : Site,u=(1,0)∨u=(0,1)∨u=(1,-1) →
      ∀ r : ℝ,1≤r→∀ k : ℕ,
        eLpNorm (centeredMax p q x u k) (ENNReal.ofReal r) (ν : Measure State)≤ENNReal.ofReal (K*r*Real.sqrt k))
    (x u : Site) (hu : u=(1,0)∨u=(0,1)∨u=(1,-1)) (i : ℤ) :
    MemLp (fun s=>increment s x (x+i•u)) 2 (ν : Measure State) := by
  let k := i.natAbs
  let y := x+i•u
  have hb := H x u hu 2 (by norm_num) k
  have hn : ENNReal.ofReal (2:ℝ)=(2:ℝ≥0∞) := by norm_num
  rw [hn] at hb
  have hMax : MemLp (centeredMax p q x u k) 2 (ν : Measure State) :=
    hb.trans_lt ENNReal.ofReal_lt_top
  have hc : MemLp (centered p q x y) 2 (ν : Measure State) := by
    apply hMax.mono' (measurable_centered p q x y).aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs]
    exact le_centeredMax p q x u (by simp [k]) s
  have hC : MemLp (fun _ : State=>p*(y-x).1+q*(y-x).2) 2 (ν : Measure State) := memLp_const _
  have h := hc.add hC
  convert h using 1
  funext s
  change increment s x y=centered p q x y s+(p*(y-x).1+q*(y-x).2)
  unfold centered
  ring

theorem stationary_all_increment_L2 (ν : ProbabilityMeasure State) (p q K : ℝ)
    (H : ∀ x u : Site,u=(1,0)∨u=(0,1)∨u=(1,-1) →
      ∀ r : ℝ,1≤r→∀ k : ℕ,
        eLpNorm (centeredMax p q x u k) (ENNReal.ofReal r) (ν : Measure State)≤ENNReal.ofReal (K*r*Real.sqrt k))
    (x y : Site) : MemLp (fun s=>increment s x y) 2 (ν : Measure State) := by
  let z : Site := (y.1,x.2)
  have hz : x+(y.1-x.1)•((1,0):Site)=z := by
    ext <;> simp [z] <;> omega
  have hy : z+(y.2-x.2)•((0,1):Site)=y := by
    ext <;> simp [z] <;> omega
  have h1 := stationary_axis_L2 ν p q K H x (1,0) (Or.inl rfl) (y.1-x.1)
  have h2 := stationary_axis_L2 ν p q K H z (0,1) (Or.inr (Or.inl rfl)) (y.2-x.2)
  rw [hz] at h1
  rw [hy] at h2
  convert (h1.add h2) using 1
  funext s
  exact (increment_add s x z y).symm

theorem uniform_Busemann_L2_mean (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) (B : BusemannField)
    (hM : Measurable B) (hB : BusemannLimit uniformWeights v B) :
    let p := label uniformWeights (deriv (simplex uniformWeights) v)
    let q := price uniformWeights p
    ∀ a b : Site,
      MemLp (fun ω=>B ω a b) 2 (iid uniformWeights) ∧
      (∫ ω,B ω a b ∂iid uniformWeights)=p*(b-a).1+q*(b-a).2 := by
  let d := deriv (simplex uniformWeights) v
  let p := label uniformWeights d
  let q := price uniformWeights p
  have hp := mean_lt_label uniform_conditionB d
  have hc : v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights p) := by
    change v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights (label uniformWeights d))
    rw [slope_label uniform_conditionB]
    exact deriv_contact uniform_conditionB hv ((simplex_regular uniform_conditionB).1 _ hv)
  obtain ⟨K,hK,H⟩ := directional_field uniform_conditionB hp le_rfl
  obtain ⟨ν,B',hν,hh,hi,he,hs,hcl,hrep,hMax⟩ := H p (left_mem_Icc.mpr le_rfl)
  have hbe := hB.unique (hrep.limit hc) hv
  dsimp only
  intro a b
  have hE : (fun ω=>B ω a b)=ᵐ[iid uniformWeights](fun ω=>B' ω a b) :=
    hbe.mono fun ω hw=>congrArg (fun f=>f a b) hw
  have F : Measurable (fun ω=>B' ω a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hrep.1)
  have hw := hν.weights_preserving rfl
  have hstate : (fun s=>B' (weights s) a b)=ᵐ[(ν : Measure State)](fun s=>increment s a b) :=
    hrep.2.1.mono fun s H=>H a b
  constructor
  · apply (memLp_congr_ae hE).mpr
    rw [←hw.map_eq]
    apply (memLp_map_measure_iff F.aestronglyMeasurable hw.measurable.aemeasurable).mpr
    exact (memLp_congr_ae hstate).mpr (stationary_all_increment_L2 ν p q K hMax a b)
  · rw [integral_congr_ae hE,←hw.map_eq,integral_map hw.measurable.aemeasurable F.aestronglyMeasurable,
      integral_congr_ae hstate]
    exact he a b

#print axioms uniform_Busemann_L2_mean
end KpzJumpAudit
