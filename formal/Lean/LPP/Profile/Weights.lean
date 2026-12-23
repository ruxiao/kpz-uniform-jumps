module

public import LPP.Profile.Basic
public import LPP.Shape.UniformStationary
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Product law of the reversed array, p. 52

The row index may run over all layers or over any injectively indexed
family of layers. Each row has the full product law on stations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory

namespace LPP.Profile
open Stationary

def rowLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure Row :=
  Measure.infinitePi fun _ : ℤ => μ

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (rowLaw μ) := by
  unfold rowLaw
  infer_instance

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
variable (hν : RecoveringLaw (iidLaw μ) ν)
include hν

theorem weights_independent :
    iIndepFun (fun x s => weights s x) (ν : Measure State) := by
  have hw : MeasurePreserving weights (ν : Measure State) (iid μ) :=
    hν.weights_preserving rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by unfold weights; fun_prop)]
  refine hw.map_eq.trans ?_
  unfold iid
  congr 1
  funext x
  exact ((measurePreserving_eval_infinitePi (fun _ : Site => μ) x).comp hw).map_eq.symm

theorem W_preserving (t : ℤ) :
    MeasurePreserving (W t) (ν : Measure State) (rowLaw μ) := by
  have he : Function.Injective (fun i : ℤ => -(site i t)) := by
    intro i j hij
    exact congrArg Prod.fst (neg_injective hij)
  have hp : MeasurePreserving (fun ω : Environment => fun i => ω (-(site i t)))
      (iid μ) (rowLaw μ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Site => μ) he⟩
  exact hp.comp (hν.weights_preserving rfl)

theorem rows_preserving {ι : Type*} {f : ι → ℤ} (hf : Function.Injective f) :
    MeasurePreserving (fun s u => W (f u) s) (ν : Measure State)
      (Measure.infinitePi fun _ : ι => rowLaw μ) := by
  let e (a : ι × ℤ) := -(site a.2 (f a.1))
  have he : Function.Injective e := by
    intro x y hxy
    have hsite : site x.2 (f x.1) = site y.2 (f y.1) := neg_injective hxy
    exact Prod.ext (hf (by simpa only [layer_site] using congrArg layer hsite))
      (congrArg Prod.fst hsite)
  have hp : MeasurePreserving (fun ω : Environment => fun a => ω (e a))
      (iid μ) (Measure.infinitePi fun _ : ι × ℤ => μ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Site => μ) he⟩
  have hc : MeasurePreserving (MeasurableEquiv.curry ι ℤ ℝ)
      (Measure.infinitePi fun _ : ι × ℤ => μ)
      (Measure.infinitePi fun _ : ι => rowLaw μ) :=
    ⟨by fun_prop, Measure.infinitePi_map_curry fun _ _ => μ⟩
  exact hc.comp (hp.comp (hν.weights_preserving rfl))

theorem array_preserving : MeasurePreserving (fun s t => W t s) (ν : Measure State)
    (Measure.infinitePi fun _ : ℤ => rowLaw μ) :=
  rows_preserving hν Function.injective_id

theorem future_preserving (t : ℤ) :
    MeasurePreserving (future t) (ν : Measure State) (Measure.infinitePi fun _ : Ioi t => rowLaw μ) :=
  rows_preserving hν Subtype.val_injective

theorem rows_independent : iIndepFun W (ν : Measure State) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_W]
  exact (array_preserving hν).map_eq.trans (congrArg Measure.infinitePi
    (funext fun t => (W_preserving hν t).map_eq.symm))

end LPP.Profile
