module

public import LPP.Shape.UniformStationary
public import LPP.Shape.Limit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith

/-!
# Identification of the vertical mean, pp. 35–36

Proved given an integrable recovering law with marginal (B)
and the first absolute moment estimate of (3.2) at a label
above the horizontal axis growth rate. The estimate makes the horizontal
slope deterministic. A recovering direction then identifies the vertical
slope by the supremum formula for the price.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {π : ProbabilityMeasure Environment} {ν : ProbabilityMeasure State}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : State} {p : ℝ}

/-- The first moment bound in (3.2) suffices to fix the horizontal slope. -/
theorem RecoveringLaw.horizontal_slope (h : RecoveringLaw π ν)
    (hint : Integrable (fromZero (1, 0)) (ν : Measure State))
    {C : ℝ} (hC : ∀ n : ℕ, 0 < n →
      eLpNorm (fun s ↦ increment s 0 (n • (1, 0)) - n * p) 1 (ν : Measure State) ≤
        ENNReal.ofReal (C * Real.sqrt n)) :
    ∀ᵐ s ∂(ν : Measure State), slope ν (1, 0) s = p := by
  let f := fun (n : ℕ) (s : State) ↦ increment s 0 (n • (1, 0)) / n
  have h₁ : TendstoInMeasure (ν : Measure State) f atTop (slope ν (1, 0)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (h.direction_l1 _ hint)
  refine tendstoInMeasure_ae_unique h₁ (h := fun _ ↦ p) ?_
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C / Real.sqrt n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := C)).div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : f n - (fun _ ↦ p) = (n : ℝ)⁻¹ •
      (fun s ↦ increment s 0 (n • (1, 0)) - n * p) := by
    funext s
    simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hn'.ne', div_eq_inv_mul]
  rw [he, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hn'.le)]
  refine (mul_le_mul_of_nonneg_left (hC n hn) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn'.le), ← div_eq_inv_mul]
  congr 1
  rw [div_eq_div_iff hn'.ne' (Real.sqrt_pos_of_pos hn').ne', mul_assoc,
    Real.mul_self_sqrt hn'.le]

private theorem vertical_of_contact (hμ : ConditionB μ)
    (hp : Shape.realShape μ (1, 0) < p) (hs : slope ν (1, 0) s = p)
    (hdom : ∀ w : ℝ × ℝ, 0 ≤ w → Shape.realShape μ w ≤ plane ν s w)
    {z : ℝ × ℝ} (hz : 0 ≤ z) (hl : z.1 + z.2 = 1)
    (he : Shape.realShape μ z = plane ν s z) :
    slope ν (0, 1) s = Shape.price μ p ∧ 0 < z.2 ∧
      ∃ ρ ∈ Shape.contacts μ p, z = z.2 • (ρ, (1 : ℝ)) := by
  have hpos : 0 < z.2 := by
    refine lt_of_le_of_ne hz.2 fun hzero ↦ ?_
    have h1 : z.1 = 1 := by simpa only [← hzero, add_zero] using hl
    have hze : z = (1, 0) := Prod.ext h1 hzero.symm
    rw [hze] at he
    exact hp.ne (by simpa [plane, hs] using he)
  let ρ := z.1 / z.2
  have hρ : 0 ≤ ρ := div_nonneg hz.1 hpos.le
  have hzρ : z = z.2 • (ρ, (1 : ℝ)) := by
    ext <;> simp [ρ, mul_div_cancel₀ _ hpos.ne']
  have hm : 0 ≤ (ρ, (1 : ℝ)) := ⟨hρ, zero_le_one⟩
  have heρ : Shape.crossSection μ ρ = p * ρ + slope ν (0, 1) s := by
    have h' : Shape.realShape μ (z.2 • (ρ, (1 : ℝ))) = plane ν s (z.2 • (ρ, (1 : ℝ))) :=
      (congrArg _ hzρ).symm.trans (he.trans (congrArg _ hzρ))
    rw [Shape.realShape_smul hμ _ hpos.le _ hm, plane_smul ν s _ hpos.le _ hm] at h'
    simpa only [Shape.crossSection, plane, hs, one_mul, mul_comm ρ] using
      mul_left_cancel₀ hpos.ne' h'
  have hprice : Shape.price μ p = slope ν (0, 1) s := by
    unfold Shape.price
    apply IsGreatest.csSup_eq
    refine ⟨⟨ρ, hρ, by simp only [heρ, add_sub_cancel_left]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hle := hdom (x, 1) ⟨hx, zero_le_one⟩
    simp only [plane, hs, one_mul, mul_comm x] at hle
    exact sub_le_iff_le_add'.mpr hle
  refine ⟨hprice.symm, hpos, ρ, ⟨hρ, ?_⟩, hzρ⟩
  rw [Shape.deficit, heρ, hprice, sub_self]

/-- Simultaneous identification of both slopes and all recovering directions,
conditional on the horizontal moment bound of (3.2). -/
theorem RecoveringLaw.identification (h : RecoveringLaw π ν) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (hp : (∫ x, x ∂μ) < p)
    {C : ℝ} (hC : ∀ n : ℕ, 0 < n →
      eLpNorm (fun s ↦ increment s 0 (n • (1, 0)) - n * p) 1 (ν : Measure State) ≤
        ENNReal.ofReal (C * Real.sqrt n)) :
    ∀ᵐ s ∂(ν : Measure State), slope ν (1, 0) s = p ∧
      slope ν (0, 1) s = Shape.price μ p ∧
      ∀ γ, RecoveringPath s γ → ∀ z, AccumulationDirection γ z →
        0 < z.2 ∧ ∃ ρ ∈ Shape.contacts μ p, z = z.2 • (ρ, (1 : ℝ)) := by
  have hc := Shape.continuousOn_realShape hμ
  rw [← Shape.realShape_unit hμ] at hp
  filter_upwards [h.horizontal_slope (hint _) hC, h.realShape_le_plane hμ hm hint,
    h.exists_contact hμ hm hint hc, h.contact hμ hm hint hc] with s hs hd he ht
  obtain ⟨z, hz, hl, hze⟩ := he
  refine ⟨hs, (vertical_of_contact hμ hp hs hd hz hl hze).1, ?_⟩
  intro γ hγ w hw
  obtain ⟨hw₀, hw₁⟩ := hγ.direction_mem hw
  exact (vertical_of_contact hμ hp hs hd hw₀ hw₁ (ht _ hγ _ hw)).2


/-- Translation invariance and the tower property give the expected increment
between arbitrary lattice sites from the directional slope. -/
theorem RecoveringLaw.integral_increment (h : RecoveringLaw π ν) (x y : Site) :
    (∫ s, increment s x y ∂(ν : Measure State)) =
      ∫ s, slope ν (y - x) s ∂(ν : Measure State) := by
  have hsm : StronglyMeasurable (fromZero (y - x)) := by
    apply Continuous.stronglyMeasurable
    unfold fromZero increment height
    fun_prop
  have ht := integral_map_of_stronglyMeasurable (h.preserving x).measurable hsm
    (μ := (ν : Measure State))
  rw [(h.preserving x).map_eq] at ht
  rw [slope, integral_condExp (MeasurableSpace.invariants_le _)]
  simpa only [fromZero, shift_increment, zero_add, sub_add_cancel] using ht.symm

/-- The mean formula of Lemma 3.1, conditional on the same inputs as
`RecoveringLaw.identification`. There is no ordering restriction on the two sites. -/
theorem RecoveringLaw.mean_increment (h : RecoveringLaw π ν) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (hp : (∫ x, x ∂μ) < p)
    {C : ℝ} (hC : ∀ n : ℕ, 0 < n →
      eLpNorm (fun s ↦ increment s 0 (n • (1, 0)) - n * p) 1 (ν : Measure State) ≤
        ENNReal.ofReal (C * Real.sqrt n))
    (x y : Site) :
    (∫ s, increment s x y ∂(ν : Measure State)) =
      p * (y - x).1 + Shape.price μ p * (y - x).2 := by
  rw [h.integral_increment]
  have hs : slope ν (y - x) =ᵐ[(ν : Measure State)]
      fun _ ↦ p * (y - x).1 + Shape.price μ p * (y - x).2 := by
    filter_upwards [h.identification hμ hm hint hp hC, h.slope_linear hint] with s he hl
    rw [hl, he.1, he.2.1, mul_comm _ p, mul_comm _ (Shape.price μ p)]
  rw [integral_congr_ae hs, integral_const, probReal_univ, one_smul]

end LPP.Stationary

