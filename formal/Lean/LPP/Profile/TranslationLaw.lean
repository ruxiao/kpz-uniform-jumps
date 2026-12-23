module

public import LPP.Profile.TranslationVariation
public import LPP.Profile.TranslationMeasurable
import Mathlib.Tactic.Ring

/-!
# Stationarity of the shift displacement, pp. 57–58

Pinning after translating the input preserves its law independently of the
later weights. On the original joint space, translating all data in space
shifts the signed displacements and the output differences together.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory

namespace LPP.Profile
open Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {π : ProbabilityMeasure Environment} {v : ℝ}

@[fun_prop] theorem continuous_lifted (a : ℝ) :
    Continuous (fun h => lifted h a) := by
  unfold lifted
  fun_prop

@[fun_prop] theorem measurable_Dstar (j : ℤ) (s : ℕ) (a : ℝ) : Measurable (Dstar j s a) := by
  have h₀ := continuous_pinned (-(s:ℤ))
  have h₁ := (continuous_lifted a).comp h₀
  exact (((continuous_apply j).comp (continuous_Qs_comp (continuous_later s) h₁ s)).sub
    ((continuous_apply j).comp (continuous_Qs_comp (continuous_later s) h₀ s))).measurable

theorem later_cons (s : ℕ) (σ : State) :
    later (s+1) σ 0 = W (-(s:ℤ)) σ ∧ (fun n => later (s+1) σ (n+1)) = later s σ := by
  constructor
  · unfold later; congr 1; omega
  · funext n; unfold later; congr 1; omega

theorem Qs_later_H (hν : RecoveringLaw π ν) :
    ∀ᵐ σ ∂(ν : Measure State), ∀ s : ℕ,
      Qs (later s σ) s (H (-(s : ℤ)) σ) = H 0 σ := by
  filter_upwards [H_update hν] with σ hσ s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Qs_cons, (later_cons s σ).1, (later_cons s σ).2,
      show -((s + 1 : ℕ) : ℤ) = -(s : ℤ) - 1 by omega, ← hσ]
    exact ih

theorem Qs_later_pinned (hν : RecoveringLaw π ν) :
    ∀ᵐ σ ∂(ν : Measure State), ∀ (s : ℕ) (j : ℤ),
      Qs (later s σ) s (pinned (-(s : ℤ)) σ) j = H 0 σ j - H (-(s : ℤ)) σ 0 := by
  filter_upwards [Qs_later_H hν] with σ hσ s j
  rw [pinned, Qs_pin, hσ]

theorem Dstar_unpinned (j : ℤ) (s : ℕ) (a : ℝ) (σ : State) :
    Dstar j s a σ =
      Qs (later s σ) s (lifted (H (-(s : ℤ)) σ) a) j -
        Qs (later s σ) s (H (-(s : ℤ)) σ) j := by
  have he (h : Row) : lifted (pin h) a = fun k => lifted h a k + (-h 0) := by
    funext k
    unfold lifted pin
    ring
  rw [Dstar, pinned, he, Qs_add_const, Qs_pin]
  ring

theorem Dstar_shift (j r : ℤ) (s : ℕ) (a : ℝ) (σ : State) :
    Dstar j s a (shift (-(site r 0)) σ) = Dstar (j + r) s a σ := by
  have hw : later s (shift (-(site r 0)) σ) = fun n k => later s σ n (k+r) := by
    funext n k
    simp only [later, W_shift, add_zero]
  have hh : H (-(s : ℤ)) (shift (-(site r 0)) σ) =
      fun k => H (-(s : ℤ)) σ (k + r) + (-H 0 σ r) := by
    funext k
    rw [H_shift, add_zero, sub_eq_add_neg]
  have h₁ : lifted (H (-(s : ℤ)) (shift (-(site r 0)) σ)) a =
      fun k => lifted (H (-(s : ℤ)) σ) a (k+r) + (-H 0 σ r) := by
    funext k
    rw [hh, lifted, lifted, add_right_comm k]
    ring
  rw [Dstar_unpinned, Dstar_unpinned, h₁, hh, hw, Qs_add_const, Qs_add_const]
  dsimp only
  rw [Qs_spatial (later s σ) s (lifted (H (-(s : ℤ)) σ) a) j r,
    Qs_spatial (later s σ) s (H (-(s : ℤ)) σ) j r, add_sub_add_right_eq_sub]

/-- Joint stationarity with all heights measured from the translated origin. -/
theorem identDistrib_Dstar_H (hν : RecoveringLaw π ν) (r : ℤ) (s : ℕ) (a : ℝ) :
    IdentDistrib (fun σ => ((fun j => Dstar (j + r) s a σ),
        fun i => H 0 σ (i + r) - H 0 σ r))
      (fun σ => ((fun j => Dstar j s a σ), H 0 σ)) (ν : Measure State) (ν : Measure State) := by
  have hf : Measurable (fun σ => ((fun j => Dstar j s a σ), H 0 σ)) :=
    (Measurable.of_eval fun j => measurable_Dstar j s a).prodMk (measurable_H 0)
  have h := identDistrib_shift hν hf r 0
  have he : (fun σ => ((fun j => Dstar j s a σ), H 0 σ)) ∘ shift (-(site r 0)) =
      fun σ => ((fun j => Dstar (j + r) s a σ), fun i => H 0 σ (i + r) - H 0 σ r) := by
    funext σ
    exact Prod.ext (funext fun j => Dstar_shift j r s a σ)
      (funext fun i => H_shift i 0 r 0 σ)
  rwa [he] at h


theorem identDistrib_pin_lifted (hν : RecoveringLaw π ν) (t : ℤ) (a : ℝ) :
    IdentDistrib (fun σ => pin (lifted (pinned t σ) a)) (pinned t)
      (ν : Measure State) (ν : Measure State) := by
  have he : (fun σ => pin (lifted (pinned t σ) a)) =
      fun σ i => H t σ (i + 1) - H t σ 1 := by
    funext σ i
    simp [pinned, pin, lifted]
  rw [he]
  exact (identDistrib_row hν 1 t).trans (identDistrib_pinned hν t).symm

variable (hν : RecoveringLaw (iidLaw μ) ν) (hv : v ∈ Ioo (0 : ℝ) 1)
  (hlim : DirectionalLimit ν v)
include hν hv hlim

theorem indep_pinned_later (s : ℕ) :
    IndepFun (pinned (-(s : ℤ))) (later s) (ν : Measure State) := by
  let e (n : ℕ) : Ioi (-(s : ℤ)) := ⟨-(s:ℤ)+n+1, by rw [mem_Ioi]; omega⟩
  have hf : Measurable (fun w : Ioi (-(s : ℤ)) → Row => fun n => w (e n)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact (indep_pinned_future hν hv hlim (-(s : ℤ))).comp measurable_id hf

theorem identDistrib_lifted_output (s : ℕ) (a : ℝ) :
    IdentDistrib (fun σ => Qs (later s σ) s (pin (lifted (pinned (-(s:ℤ)) σ) a)))
      (fun σ => Qs (later s σ) s (pinned (-(s:ℤ)) σ))
      (ν : Measure State) (ν : Measure State) := by
  have hi := (indep_pinned_later hν hv hlim s).symm
  have hp := measurable_pin.comp (continuous_lifted a).measurable
  have hi' := hi.comp measurable_id hp
  have hw := (continuous_later s).measurable
  have hh := measurable_pinned (-(s : ℤ))
  have hh' := hp.comp hh
  have he : IdentDistrib (fun σ => (later s σ, pin (lifted (pinned (-(s:ℤ)) σ) a)))
      (fun σ => (later s σ, pinned (-(s:ℤ)) σ)) (ν : Measure State) (ν : Measure State) := by
    refine ⟨(hw.prodMk hh').aemeasurable, (hw.prodMk hh).aemeasurable, ?_⟩
    refine (hi'.map_prod_eq_prod_map_map hw.aemeasurable hh'.aemeasurable).trans
      (Eq.trans ?_ (hi.map_prod_eq_prod_map_map hw.aemeasurable hh.aemeasurable).symm)
    exact congrArg ((ν : Measure State).map (later s) |>.prod)
      (identDistrib_pin_lifted hν (-(s : ℤ)) a).map_eq
  exact he.comp (measurable_Qs s)

end LPP.Profile
