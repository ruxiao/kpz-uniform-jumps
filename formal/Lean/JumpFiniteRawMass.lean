import JumpRawPathTail
import JumpPathBridgeReverse

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def finiteRawBad (n : ℕ) (c : ℝ) : Set (Site n → ℝᵒᵈ) :=
  {ω | ∃ y : Fin (n+1), ∃ p : Path n y, (1-c)*(n:ℝ)+1 < prefixScore ω 0 0 p n}

theorem measurableSet_finiteRawBad (n : ℕ) (c : ℝ) : MeasurableSet (finiteRawBad n c) := by
  have he : finiteRawBad n c = ⋃ y : Fin (n+1), ⋃ p : Path n y,
      {ω | (1-c)*(n:ℝ)+1 < prefixScore ω 0 0 p n} := by
    ext ω
    simp [finiteRawBad]
  rw [he]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun p =>
    measurableSet_lt measurable_const (measurable_prefixScore p 0 0 n)

/-- The genuine lattice raw-path event transfers to the exact finite
antidiagonal path model. No maximizing-path conditioning is used. -/
theorem finiteRawBad_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) :
    ∃ c₀ c : ℝ, 0<c₀ ∧ 0<c ∧ ∀ n : ℕ, 0<n →
      (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real (finiteRawBad n c₀)
        ≤ Real.exp (-c*n) := by
  obtain ⟨c₀,c,hc₀,hc,hbound⟩ := exists_rawPathMass hμ
  refine ⟨c₀,c,hc₀,hc,?_⟩
  intro n hn
  let P := LPP.iid μ
  let Q := Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))
  let f := latticeRead n
  have hf : MeasurePreserving f P Q := latticeRead_law n μ
  have hsub : ∀ᵐ ω ∂P, ω ∈ f ⁻¹' finiteRawBad n c₀ → ω∈rawPathBad μ n c₀ := by
    filter_upwards [hμ.ae_weights] with ω hω hbad
    by_contra hgood
    obtain ⟨y,p,hp⟩ := hbad
    let q := finiteGraphPrefix p n le_rfl
    let q' : LPP.Path 0 (latticeEndpoint n y) := (lattice_start p) ▸ (lattice_end p) ▸ q
    have he : q'.arrival ω=q.arrival ω :=
      cast_path_arrival (lattice_start p) (lattice_end p) q ω
    have H := raw_arrival_bound_from_notMem μ n c₀ ω hω hgood q' (upstream_length n y q')
    rw [he,finiteGraph_arrival p n le_rfl] at H
    rw [prefix_plane _ _ _ _ _ le_rfl,zero_mul,zero_mul,sub_zero,sub_zero] at hp
    exact (not_lt_of_ge H) hp
  have he : P.real (f ⁻¹' finiteRawBad n c₀) = Q.real (finiteRawBad n c₀) := by
    unfold Measure.real
    rw [hf.measure_preimage (measurableSet_finiteRawBad n c₀).nullMeasurableSet] <;> rfl
  rw [←he]
  have H : P.real (f ⁻¹' finiteRawBad n c₀) ≤ P.real (rawPathBad μ n c₀) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact H.trans (by exact_mod_cast hbound (n:ℤ) (by exact_mod_cast hn))

#print axioms finiteRawBad_bound
end KpzJumpAudit.FiniteLPP
