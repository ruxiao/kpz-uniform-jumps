module

public import LPP.Profile.Marked

/-! # Measurable dependence on the two replacement weights, (4.5) -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Profile
open Stationary

variable {Ω : Type*} [MeasurableSpace Ω] {S : Ω → State}
  {A U V' : Ω → ℝ} {s : ℕ} {x i j : ℤ}

@[fun_prop] theorem measurable_later (s : ℕ) : Measurable (later s) :=
  Measurable.of_eval fun _ => measurable_W _

@[fun_prop] theorem measurable_modified (s : ℕ) (x : ℤ) (hS : Measurable S)
    (ha : Measurable A) (hu : Measurable U) (hv : Measurable V') :
    Measurable fun b => modified s x (A b) (U b) (V' b) (S b) := by
  refine Measurable.of_eval fun k => ?_
  simp only [modified, marked, base]
  split_ifs <;> fun_prop

@[fun_prop] theorem measurable_markedOutput (s : ℕ) (x : ℤ) (hS : Measurable S)
    (ha : Measurable A) (hu : Measurable U) (hv : Measurable V') :
    Measurable fun b => markedOutput s x (A b) (U b) (V' b) (S b) :=
  measurable_Qs_comp ((measurable_later s).comp hS)
    (measurable_modified s x hS ha hu hv) s

@[fun_prop] theorem measurable_markedAncestor (s : ℕ) (x i : ℤ) (hS : Measurable S)
    (ha : Measurable A) (hu : Measurable U) (hv : Measurable V') :
    Measurable fun b => markedAncestor s x i (A b) (U b) (V' b) (S b) :=
  measurable_ancestor_comp ((measurable_later s).comp hS)
    (measurable_modified s x hS ha hu hv) s i

theorem measurableSet_markedPair (s : ℕ) (x i j : ℤ) (hS : Measurable S)
    (ha : Measurable A) (hu : Measurable U) (hv : Measurable V') :
    MeasurableSet {b | MarkedPair s x i j (A b) (U b) (V' b) (S b)} :=
  (measurableSet_eq_fun (measurable_markedAncestor s x i hS ha hu hv) measurable_const).inter
    (measurableSet_eq_fun (measurable_markedAncestor s x j hS ha hu hv) measurable_const)

/-- The boosted experiment on p. 53. At each of the two marked sites the
boost is added to its independent weight on layer -s. -/
def Boost (s : ℕ) (x i j : ℤ) (a α β : ℝ) (σ : State) : Prop :=
  MarkedPair s x i j a (W (-(s:ℤ)) σ x + α) (W (-(s:ℤ)) σ (x+1) + β) σ

theorem measurableSet_boost (s : ℕ) (x i j : ℤ) (hS : Measurable S)
    (ha : Measurable A) (hu : Measurable U) (hv : Measurable V') :
    MeasurableSet {b | Boost s x i j (A b) (U b) (V' b) (S b)} :=
  measurableSet_markedPair s x i j hS ha
    ((((measurable_pi_apply x).comp (measurable_W _)).comp hS).add hu)
    ((((measurable_pi_apply (x+1)).comp (measurable_W _)).comp hS).add hv)

end LPP.Profile
