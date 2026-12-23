module

public import LPP.Stationary.CrossingReward
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Integrating the comparison over levels, pp. 32–33

Strict inequalities in the definition of a level reward allow us to test its strict
superlevel sets using a countable family of points. Clipping the rationals to the
parameter interval includes the endpoints even when the interval is a singleton.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary

/-- Total reward for crossings on the curve `(I,J)` between parameters `a` and `b`. -/
def travel (φ : ℝ → ℝ) (C : ℝ) (I J : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t : ℝ, crossingReward I J t (fun i => C - φ (t - i)) (Icc a b) b

variable {φ : ℝ → ℝ} {C : ℝ}

theorem travel_test_le (hb : ∀ x, |φ x| ≤ C) (t i : ℝ) : C - φ (t - i) ≤ 2 * C := by
  linarith [(abs_le.mp (hb (t - i))).1]

theorem travel_test_bdd (hb : ∀ x, |φ x| ≤ C) (t : ℝ) :
    BddAbove (range fun i => C - φ (t - i)) := by
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact travel_test_le hb t i

theorem travel_test_nonneg (hb : ∀ x, |φ x| ≤ C) (t i : ℝ) : 0 ≤ C - φ (t - i) :=
  sub_nonneg.mpr (abs_le.mp (hb _)).2

theorem travel_test_mono (hm : Monotone φ) (C t : ℝ) :
    Monotone (fun i => C - φ (t - i)) :=
  fun _ _ hij => sub_le_sub le_rfl (hm (sub_le_sub le_rfl hij))

private theorem lt_level_iff {I J ψ : ℝ → ℝ} (hi : Continuous I) (hj : Continuous J)
    (hψ : Continuous ψ) (hb : BddAbove (range ψ)) {a b c t : ℝ} (hc : 0 ≤ c) :
    c < levelReward I J t ψ (Icc a b) ↔
      a ≤ b ∧ ∃ q : ℚ, J (max a (min b (q : ℝ))) < t ∧
        c < ψ (I (max a (min b (q : ℝ)))) := by
  constructor
  · intro h
    have hx : ∃ x ∈ Icc a b, J x < t ∧ c < ψ (I x) := by
      by_contra! hn
      exact h.not_ge (levelReward_le hc (fun x hx hjx => hn x hx hjx))
    obtain ⟨x, hxab, hxj, hxi⟩ := hx
    let f (u : ℝ) := max a (min b u)
    have hf : Continuous f := continuous_const.max (continuous_const.min continuous_id)
    have hfx : f x = x := by simp [f, min_eq_right hxab.2, max_eq_right hxab.1]
    have hopen : IsOpen {u : ℝ | J (f u) < t ∧ c < ψ (I (f u))} :=
      (isOpen_lt (hj.comp hf) continuous_const).inter
        (isOpen_lt continuous_const (hψ.comp (hi.comp hf)))
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hopen
      ⟨x, by simpa only [mem_ofPred_eq, hfx] using And.intro hxj hxi⟩
    exact ⟨hxab.1.trans hxab.2, q, hq⟩
  · rintro ⟨hab, q, hjq, hq⟩
    exact hq.trans_le (le_levelReward hb ⟨le_max_left .., max_le hab (min_le_left ..)⟩ hjq)

variable {Ω : Type*} [MeasurableSpace Ω] {I J : Ω → ℝ → ℝ} {a b t : Ω → ℝ}

/-- Measurability when both the curve and the crossing level depend on a parameter. -/
theorem measurable_crossingReward (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ C)
    (hi : ∀ ω, Continuous (I ω)) (hj : ∀ ω, Continuous (J ω))
    (hI : ∀ f : Ω → ℝ, Measurable f → Measurable (fun ω => I ω (f ω)))
    (hJ : ∀ f : Ω → ℝ, Measurable f → Measurable (fun ω => J ω (f ω)))
    (ha : Measurable a) (hb' : Measurable b) (ht : Measurable t) :
    Measurable (fun ω => crossingReward (I ω) (J ω) (t ω)
      (fun i => C - φ (t ω - i)) (Icc (a ω) (b ω)) (b ω)) := by
  have hp (f : Ω → ℝ) (hf : Measurable f) :
      Measurable (fun ω => C - φ (t ω - I ω (f ω))) :=
    measurable_const.sub (hφ.measurable.comp (ht.sub (hI f hf)))
  unfold crossingReward terminalReward
  refine Measurable.sub ?_ (Measurable.ite (measurableSet_lt (hJ b hb') ht)
    (hp b hb') measurable_const)
  apply measurable_of_Ioi
  intro c
  by_cases hc : 0 ≤ c
  · let f (q : ℚ) (ω : Ω) := max (a ω) (min (b ω) (q : ℝ))
    have hf (q : ℚ) : Measurable (f q) := ha.max (hb'.min measurable_const)
    have he : (fun ω => levelReward (I ω) (J ω) (t ω)
          (fun i => C - φ (t ω - i)) (Icc (a ω) (b ω))) ⁻¹' Ioi c =
        {ω | a ω ≤ b ω} ∩ ⋃ q : ℚ, ({ω | J ω (f q ω) < t ω} ∩
          {ω | c < C - φ (t ω - I ω (f q ω))}) := by
      ext ω
      simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      exact lt_level_iff (hi ω) (hj ω)
        (continuous_const.sub (hφ.comp (continuous_const.sub continuous_id)))
        (travel_test_bdd hb (t ω)) hc
    rw [he]
    exact (measurableSet_le ha hb').inter (MeasurableSet.iUnion fun q =>
      (measurableSet_lt (hJ _ (hf q)) ht).inter (measurableSet_lt measurable_const (hp _ (hf q))))
  · have he : (fun ω => levelReward (I ω) (J ω) (t ω)
        (fun i => C - φ (t ω - i)) (Icc (a ω) (b ω))) ⁻¹' Ioi c = univ :=
      eq_univ_of_forall fun ω => (lt_of_not_ge hc).trans_le
        (levelReward_nonneg _ _ _ _ (travel_test_bdd hb (t ω)))
    rw [he]
    exact MeasurableSet.univ

theorem measurable_travel (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ C)
    (hi : ∀ ω, Continuous (I ω)) (hj : ∀ ω, Continuous (J ω))
    (hI : Measurable (Function.uncurry I)) (hJ : Measurable (Function.uncurry J))
    (ha : Measurable a) (hb' : Measurable b) :
    Measurable (fun ω => travel φ C (I ω) (J ω) (a ω) (b ω)) := by
  have h := measurable_crossingReward (Ω := Ω × ℝ) (I := fun z => I z.1)
    (J := fun z => J z.1) hφ hb (fun z => hi z.1) (fun z => hj z.1)
    (fun _ hf => hI.comp (measurable_fst.prodMk hf))
    (fun _ hf => hJ.comp (measurable_fst.prodMk hf))
    (ha.comp measurable_fst) (hb'.comp measurable_fst) measurable_snd
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end LPP.Stationary
