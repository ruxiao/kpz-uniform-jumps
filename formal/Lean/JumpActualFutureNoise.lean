import JumpActualCenteredProfile
import LPP.Profile.Independence

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory LPP LPP.Stationary LPP.Profile LPP.Directional
namespace KpzJumpAudit

/-- Index zero stands for the first actual future row; no input-layer
weights are falsely called independent of the initial profile. -/
def positiveFutureNoise (s : State) : AncNoise :=
  fun u=>W ((u.1:ℤ)+1) s u.2

def futureSite (u : ℕ×ℤ) : LPP.Site := -(site u.2 ((u.1:ℤ)+1))

theorem futureSite_injective : Function.Injective futureSite := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [futureSite,site,Prod.fst_neg,Prod.snd_neg] at h₁ h₂
  obtain ⟨a,i⟩ := x;obtain ⟨b,j⟩ := y
  simp only at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem positiveFutureNoise_preserving {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} (hν : RecoveringLaw (iidLaw μ) ν) :
    MeasurePreserving positiveFutureNoise (ν:Measure State) (Measure.infinitePi (fun _ : ℕ×ℤ=>μ)) := by
  let f : (LPP.Site→ℝ)→AncNoise := fun w u=>w (futureSite u)
  have hf : MeasurePreserving f (iid μ) (Measure.infinitePi (fun _ : ℕ×ℤ=>μ)) :=
    ⟨Measurable.of_eval fun _=>measurable_pi_apply _,Measure.map_infinitePi_infinitePi_of_inj futureSite_injective⟩
  exact hf.comp (hν.weights_preserving rfl)

theorem centeredProfile_future_preserving {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} {v : ℝ} (hν : RecoveringLaw (iidLaw μ) ν)
    (hv : v∈Ioo (0:ℝ) 1) (hlim : DirectionalLimit ν v) (d : ℝ) :
    MeasurePreserving (fun s=>(centeredProfile d s,positiveFutureNoise s)) (ν:Measure State)
      ((centeredProfileLaw ν d).prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))) := by
  let f : Row→AncInput := fun h i=>h i-d*i
  let g : (Ioi (0:ℤ)→Row)→AncNoise := fun w u=>w ⟨(u.1:ℤ)+1,by change (0:ℤ)<(u.1:ℤ)+1;omega⟩ u.2
  have hf : Measurable f := Measurable.of_eval fun i=>(measurable_pi_apply i).sub measurable_const
  have hg : Measurable g := Measurable.of_eval fun u=>(measurable_pi_apply u.2).comp (measurable_pi_apply _)
  have hi := (indep_pinned_future hν hv hlim 0).comp hf hg
  change IndepFun (centeredProfile d) positiveFutureNoise (ν:Measure State) at hi
  have hp : MeasurePreserving (centeredProfile d) (ν:Measure State) (centeredProfileLaw ν d) :=
    ⟨centeredProfile_measurable d,rfl⟩
  have hq := positiveFutureNoise_preserving hν
  refine ⟨hp.measurable.prodMk hq.measurable,?_⟩
  rw [hi.map_prod_eq_prod_map_map hp.measurable.aemeasurable hq.measurable.aemeasurable,hp.map_eq,hq.map_eq]

#print axioms futureSite_injective
#print axioms centeredProfile_future_preserving
end KpzJumpAudit
