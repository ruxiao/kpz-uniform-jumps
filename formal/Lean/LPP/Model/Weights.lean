module

public import LPP.Paths.Measurable
public import LPP.Vendor.FPP.HarrisInequality
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.CDF

/-! # Vertex weights and condition (B) (pp. 1–2)
Log concavity is imposed on the distribution function. The probability space
is the full countable product. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LPP

structure ConditionB (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop where
  support : μ.support = Icc 0 1
  logConcave : ∀ a b t : ℝ, 0 < t → t < 1 →
    cdf μ a ^ (1 - t) * cdf μ b ^ t ≤ cdf μ ((1 - t) * a + t * b)
  density : ∃ (f : ℝ → ℝ) (η : ℝ), 0 < η ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
    MemLp f (ENNReal.ofReal (1 + η)) volume

def iid (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure (Site → ℝ) :=
  Measure.infinitePi (fun _ : Site => μ)

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (iid μ) := by
  unfold iid
  infer_instance

def translate (z : Site) (ω : Site → ℝ) : Site → ℝ := fun x => ω (x + z)

theorem iid_translate (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : Site) :
    MeasurePreserving (translate z) (iid μ) (iid μ) := by
  let e : Site ≃ Site := (Equiv.addRight z).symm
  have he : translate z = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Site => ℝ) e) := by
    funext ω x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change ω (e.symm (e y)) = ω y
    rw [e.symm_apply_apply]
  refine ⟨by unfold translate; fun_prop, ?_⟩
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : Site => μ) e

theorem ConditionB.ae_weights {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ConditionB μ) :
    ∀ᵐ ω ∂iid μ, ∀ x, ω x ∈ Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro x
  have hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 := by
    rw [← h.support]
    exact Measure.support_mem_ae
  exact (measurePreserving_eval_infinitePi (fun _ : Site => μ) x).quasiMeasurePreserving.ae hμ

theorem Path.departure_mem_Icc {ω : Site → ℝ} (hω : ∀ x, ω x ∈ Icc (0 : ℝ) 1)
    {x y : Site} (p : Path x y) : p.departure ω ∈ Icc 0 (p.length : ℝ) := by
  induction p with
  | nil => simp [length]
  | @cons x z y e p ih =>
    rw [Path.departure_cons, length, Nat.cast_add, Nat.cast_one]
    exact ⟨add_nonneg (hω x).1 ih.1, by rw [add_comm]; exact add_le_add ih.2 (hω x).2⟩

theorem passage_mem_Icc {ω : Site → ℝ} (hω : ∀ x, ω x ∈ Icc (0 : ℝ) 1)
    {x y : Site} (hxy : x ≤ y) :
    passage ω hxy ∈ Icc (0 : ℝ) ((layer y - layer x : ℤ) : ℝ) := by
  obtain ⟨p, hp⟩ := exists_geodesic ω hxy
  rw [← hp, ← p.length_eq, Int.cast_natCast]
  exact p.departure_mem_Icc hω

theorem ConditionB.integrable_passage {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ConditionB μ)
    {x y : Site} (hxy : x ≤ y) : Integrable (fun ω => passage ω hxy) (iid μ) := by
  refine Integrable.of_bound (measurable_passage hxy).aestronglyMeasurable
    ((layer y - layer x : ℤ) : ℝ) ?_
  filter_upwards [h.ae_weights] with ω hω
  have hp := passage_mem_Icc hω hxy
  simpa only [Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2

end LPP
