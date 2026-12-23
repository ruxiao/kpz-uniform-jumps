module

public import LPP.LowerTail.SlabTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prepending a connection to a successful slab, pp. 43–44

Condition on the slab of the original test. A successful starting column
admits an independent prefix of score at least `-Z/4` with probability at
least three quarters. The upper test is unchanged when the lower rows
are replaced. Thus the concatenated score exceeds `3 Z/4` on an event
where the original test also holds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r : ℤ} {p q Z : ℝ} {a N : ℕ}

private theorem prefix_markov (hμ : ConditionB μ) (hr : 0 < r) (hZ : 0 < Z) {i : ℕ}
    (hc : (∫ ω, (endpointValue ω p q hr (Int.natCast_nonneg i))⁻ ∂iid μ) ≤ Z / 16) :
    3 / 4 ≤ (iid μ).real {ω | -(Z / 4) ≤ endpointValue ω p q hr (Int.natCast_nonneg i)} := by
  let X (ω : Site → ℝ) := endpointValue ω p q hr (Int.natCast_nonneg i)
  let E := {ω | -(Z / 4) ≤ X ω}
  have hmX : Measurable X := measurable_rowValue_of_rows (W := id) p q _
    (fun v _ _ => measurable_pi_apply v)
  have he : MeasurableSet E := measurableSet_le measurable_const hmX
  have hi : Integrable (fun ω => (X ω)⁻) (iid μ) :=
    (integrable_endpoint hμ p q hr (Int.natCast_nonneg i)).neg.sup (integrable_const _)
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => negPart_nonneg _) hi (Z / 4)
  have hb : (iid μ).real Eᶜ ≤ 1 / 4 := by
    refine le_trans (measureReal_mono (s₂ := {ω | Z / 4 ≤ (X ω)⁻}) ?_) ?_
    · intro ω hω
      have h : X ω < -(Z / 4) := lt_of_not_ge hω
      exact (show Z / 4 ≤ -X ω by linarith only [h]).trans le_sup_left
    · apply le_of_mul_le_mul_left _ (show 0 < Z / 4 by positivity)
      exact ht.trans (hc.trans_eq (by ring))
  rw [probReal_compl_eq_one_sub he] at hb
  change 3 / 4 ≤ (iid μ).real E
  linarith only [hb]

private theorem prefix_winning_start {hm : 0 < m} {η : Site → ℝ}
    (he : η ∈ slabTest p q hm N Z (a, r)) :
    ∃ i : ℕ, a ≤ i ∧ i ≤ a + N ∧ Z < freeScore p q hm (translate (i, r) η) := by
  obtain ⟨k, hk, hw⟩ := freeStartMax_attained p q hm N (translate (a, r) η)
  have ht : translate (k, 0) (translate (a, r) η) = translate ((a + k : ℕ), r) η := by
    funext v
    simp only [translate, add_assoc, Prod.mk_add_mk, zero_add, Nat.cast_add,
      add_comm (k : ℤ) (a : ℤ)]
  change Z < freeStartMax p q hm N (translate (a, r) η) at he
  rw [hw, ht] at he
  exact ⟨a + k, Nat.le_add_right _ _, Nat.add_le_add_left hk _, he⟩


/-- Conditional on a successful upper slab, three quarters of the independent
lower slabs suffice to realize a high score from the origin. -/
theorem slab_prefix (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hr : 0 < r) (hm : 0 < m) (hZ : 0 < Z)
    (hc : ∀ i : ℕ, a ≤ i → i ≤ a + N →
      (∫ ω, (endpointValue ω p (price μ p) hr (Int.natCast_nonneg i))⁻ ∂iid μ) ≤ Z / 16) :
    (3 / 4) * (iid μ).real (slabTest p (price μ p) hm N Z (a, r)) ≤
      (iid μ).real (slabTest p (price μ p) hm N Z (a, r) ∩
        freeHigh p (price μ p) (add_pos hr hm) (3 * Z / 4)) := by
  let q := price μ p
  let A := slabTest p q hm N Z (a, r)
  let D := A ∩ freeHigh p q (add_pos hr hm) (3 * Z / 4)
  let F := joinRows r ∘ Prod.swap
  have ha : MeasurableSet A := measurableSet_slabTest ..
  have hd : MeasurableSet D := ha.inter (measurableSet_freeHigh ..)
  have hj : MeasurePreserving F ((iid μ).prod (iid μ)) (iid μ) :=
    (joinRows_preserving μ r).comp Measure.measurePreserving_swap
  have hpre := hd.preimage hj.measurable
  let G := (F ⁻¹' D).indicator (fun _ => (1 : ℝ))
  have hi : Integrable G ((iid μ).prod (iid μ)) := (integrable_const _).indicator hpre
  have he : (iid μ).real D = ∫ η, ∫ ω, G (η, ω) ∂iid μ ∂iid μ := by
    rw [← integral_prod _ hi, ← hj.measureReal_preimage hd.nullMeasurableSet]
    unfold G
    rw [integral_indicator_const _ hpre, smul_eq_mul, mul_one]
  have hfull := hj.quasiMeasurePreserving.ae (freeScore_spec hμ hp (add_pos hr hm)).1
  change 3 / 4 * (iid μ).real A ≤ (iid μ).real D
  rw [he, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ ha]
  apply integral_mono_ae ((integrable_const _).indicator ha) hi.integral_prod_left
  filter_upwards [Measure.ae_ae_of_ae_prod hfull,
    ae_all_iff.mpr (fun i : ℕ => (iid_translate μ (i, r)).quasiMeasurePreserving.ae
      (freeScore_attained hμ hp hm))] with η hf hat
  by_cases hη : η ∈ A
  · rw [indicator_of_mem hη]
    obtain ⟨i, hil, hiu, hs⟩ := prefix_winning_start hη
    obtain ⟨j, ht⟩ := hat i
    have hsection : (∫ ω, G (η, ω) ∂iid μ) =
        (iid μ).real (Prod.mk η ⁻¹' (F ⁻¹' D)) := by
      have hg (ω : Site → ℝ) : G (η, ω) =
          (Prod.mk η ⁻¹' (F ⁻¹' D)).indicator (fun _ => (1 : ℝ)) ω :=
        (indicator_comp_right (Prod.mk η) (s := F ⁻¹' D) (g := fun _ => (1 : ℝ)) (x := ω)).symm
      simp_rw [hg]
      rw [integral_indicator_const _ (hpre.preimage measurable_prodMk_left), smul_eq_mul, mul_one]
    rw [hsection]
    refine (prefix_markov hμ hr hZ (hc i hil hiu)).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [hf] with ω hω
    intro hx
    change joinRows r (ω, η) ∈ D
    refine ⟨(slabTest_congr_rows p q hm N Z (a, r) (ω := η) (η := joinRows r (ω, η))
      (fun _ hv _ => (ite_eq_right (not_lt.mpr hv)).symm)).mp hη, ?_⟩
    have h := (endpoint_joinRows ω η p q hr hm i j).trans
      ((free_le_iff hω _).mp le_rfl (i + j))
    rw [← ht] at h
    refine lt_of_lt_of_le ?_ h
    change -(Z / 4) ≤ endpointValue ω p q hr (Int.natCast_nonneg i) at hx
    linarith only [hx, hs]
  · rw [indicator_of_notMem hη]
    exact integral_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _

end LPP.LowerTail
