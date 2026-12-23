import JumpMiddleWindow
import JumpShapeWidth
import JumpPreferredLower

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Exact samplewise change of supporting plane; the argmax is not
changed because all paths to a fixed endpoint have the same tilt. -/
theorem endpointScore_tilt {n : ℕ} (y : Fin (n+1)) (ω : Site n→ℝᵒᵈ)
    (b d b' e : ℝ) :
    endpointScore y ω b d=endpointScore y ω b' e-(b-b')*n-(d-e)*y.val := by
  have he (p : Path n y) :
      prefixScore ω b d p n=prefixScore ω b' e p n-(b-b')*n-(d-e)*y.val := by
    rw [prefix_plane _ _ _ _ _ le_rfl,prefix_plane _ _ _ _ _ le_rfl,vertex_after_end p n le_rfl]
    ring
  apply le_antisymm
  · apply (endpointScore_le_iff ..).mpr
    intro p
    rw [he]
    have H := (endpointScore_le_iff y ω b' e (endpointScore y ω b' e)).mp le_rfl p
    linarith only [H]
  · obtain ⟨p,hp⟩ := endpointScore_attained y ω b' e
    rw [hp,←he p]
    exact (endpointScore_le_iff y ω b d (endpointScore y ω b d)).mp le_rfl p

/-- Whole-window loss implies an equally probable low endpoint score
at any one prescribed start and endpoint. Exact product restriction. -/
theorem start_loss_endpoint_probability (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (N T i W : ℕ) (hT : T≤N) (hi : i+T≤N) (hW : 0<W)
    (b d H p : ℝ)
    (hp : p≤(Measure.infinitePi (fun _ : Site N=>μ)).real
      (segEvent N (middleWindowPred 0 T i W false) b d H)ᶜ)
    (y : Fin (T+1)) :
    p≤(Measure.infinitePi (fun _ : Site T=>μ)).real {ω | endpointScore y ω b d < H} := by
  let a := Seg.make N 0 i T y.val (by simpa using hT) hi (Nat.le_of_lt_succ y.isLt)
  let Q := Measure.infinitePi (fun _ : Site N=>μ)
  let P := Measure.infinitePi (fun _ : Site T=>μ)
  let E : Set (Site T→ℝᵒᵈ) := {ω | endpointScore y ω b d < H}
  have hm : MeasurableSet E := measurableSet_lt (endpoint_score_measurable y b d) measurable_const
  have hsub : (segEvent N (middleWindowPred 0 T i W false) b d H)ᶜ ⊆ Seg.env a ⁻¹' E := by
    intro ω hω
    change endpointScore y (Seg.env a ω) b d < H
    by_contra! hbad
    apply hω
    exact ⟨a,⟨rfl,rfl,le_rfl,by change i < i+W;omega⟩,hbad⟩
  have ha : MeasurePreserving (Seg.env a) Q P := Seg.env_law a μ
  have hpull := ha.measureReal_preimage hm.nullMeasurableSet
  exact hp.trans ((measureReal_mono (μ:=Q) hsub).trans_eq hpull)

/-- Actual normalized preferred mean and true supporting deficit. -/
theorem preferred_deficit_at_scale (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d : ℝ) (T : ℕ) (hT : 0<T) :
    let b := intercept (simplex μ) d
    let A := timeScale T (μ:Measure ℝᵒᵈ) b d
    let y := preferredY T (μ:Measure ℝᵒᵈ) b d
    (T:ℝ)*shapeDeficit μ d (y.val/(T:ℝ))≤A ∧
      endpointNegMean T y (μ:Measure ℝᵒᵈ) b d≤A := by
  dsimp only
  let b := intercept (simplex μ) d
  let y := preferredY T (μ:Measure ℝᵒᵈ) b d
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  have h := preferredY_spec T (μ:Measure ℝᵒᵈ) b d
  have hm := preferred_le_timeScale_sub T T le_rfl (μ:Measure ℝᵒᵈ) b d
  have hmean : endpointNegMean T y (μ:Measure ℝᵒᵈ) b d≤A := by change endpointNegMean T _ _ _ _≤_;rw [h];linarith
  exact ⟨(negativeMean_ge_deficit T hT y μ hμ d).trans hmean,hmean⟩

/-- A positive Markov bound specialized to the actual preferred
endpoint negative-part moment. -/
theorem preferred_endpoint_loss_upper (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (T : ℕ) (b d A : ℝ) (hA : 0<A) :
    let y := preferredY T μ b d
    (Measure.infinitePi (fun _ : Site T=>μ)).real {ω | endpointScore y ω b d < -A} ≤
      endpointNegMean T y μ b d/A := by
  dsimp only
  let y := preferredY T μ b d
  let P := Measure.infinitePi (fun _ : Site T=>μ)
  let X := fun ω=>max 0 (-endpointScore y ω b d)
  let E := {ω : Site T→ℝᵒᵈ | endpointScore y ω b d < -A}
  have hE : MeasurableSet E := measurableSet_lt (endpoint_score_measurable y b d) measurable_const
  have hi := endpoint_neg_integrable y μ hμ b d
  have hpt : ∀ ω,(E.indicator (fun _=>A)) ω≤X ω := by
    intro ω
    by_cases h : ω∈E
    · rw [Set.indicator_of_mem h]
      exact (by change endpointScore y ω b d < -A at h;linarith : A≤-endpointScore y ω b d).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem h]
      exact le_max_left _ _
  have H := integral_mono ((integrable_const A).indicator hE) hi hpt
  rw [integral_indicator_const _ hE,smul_eq_mul] at H
  apply (le_div_iff₀ hA).2
  simpa [X,E,P,endpointNegMean] using H

#print axioms endpointScore_tilt
#print axioms start_loss_endpoint_probability
#print axioms preferred_deficit_at_scale
#print axioms preferred_endpoint_loss_upper
end KpzJumpAudit.FiniteLPP
