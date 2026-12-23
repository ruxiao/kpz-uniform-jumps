import JumpBothStripExp
import JumpMiddleFar

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Actual endpoint scores have a uniform upper tail at the time scale,
using a finite padded square and the segment's exact iid restriction. -/
theorem endpoint_upper_from_strip (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d : ℝ) (r : ℕ) (κ rate : ℝ) (hκ : 0≤κ)
    (H : ∀ N T : ℕ, 0<T → ∀ x0 z : ℝ, 1≤z →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d ((r:ℝ)^4);8*(r:ℝ)^2*W+2*W+2*T≤x0) →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d ((r:ℝ)^4);x0+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
      (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
      (normalizedStartStrip N T (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d ((r:ℝ)^4) κ x0 z)≤300*Real.exp (-rate*z))
    (T : ℕ) (hT : 0<T) (y : Fin (T+1)) (z : ℝ) (hz : 1≤z) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale T (μ : Measure ℝᵒᵈ) b d
    (Measure.infinitePi (fun _ : Site T => (μ : Measure ℝᵒᵈ))).real
      {ω | z*A<endpointScore y ω b d}≤300*Real.exp (-rate*z) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  let j : ℕ := 8*r^2*W+2*W+2*T
  let N : ℕ := j+W+3*T+16*r^2*W+T
  have ht : 0+T≤N := by unfold N;omega
  have hp : j+T≤N := by unfold N;omega
  let a := Seg.make N 0 j T y.val ht hp (by omega)
  let M : Measure (Site N → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))
  let P : Measure (Site T → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site T => (μ : Measure ℝᵒᵈ))
  letI : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Site N => (μ:Measure ℝᵒᵈ))))
  let E : Set (Site T → ℝᵒᵈ) := {ω | z*A<endpointScore y ω b d}
  let G := normalizedStartStrip N T (μ : Measure ℝᵒᵈ) b d K κ j z
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hE : MeasurableSet E := measurableSet_lt measurable_const (endpoint_score_measurable y b d)
  have hsub : Seg.env a ⁻¹' E ⊆ G := by
    intro ω hω
    have Hω : z*A<Seg.score a ω b d := hω
    obtain ⟨p,hp⟩ := endpointScore_attained (n:=Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d
    have hP : Seg.score a ω b d=prefixScore (Seg.env a ω) b d p (Seg.len a) := hp
    refine ⟨a,p,0,0,by simp [a,Seg.make,Seg.len],by simp [a,Seg.make,Seg.len],by simp [a,Seg.make,Seg.endTime,Seg.startTime,Seg.len],?_ ,?_ ,?_⟩
    · rw [Seg.pathMoving_zero]
      simp [a,Seg.make,Seg.startTime,Seg.startPos]
    · rw [Seg.pathMoving_zero]
      simp [a,Seg.make,Seg.startTime,Seg.startPos]
    · rw [prefix_zero,sub_zero,sub_self,abs_zero,mul_zero,zero_div,add_zero]
      apply (lt_div_iff₀ hA).mpr
      rwa [←hP]
  have hpad1 : 8*(r:ℝ)^2*W+2*W+2*T≤(j:ℝ) := by unfold j;push_cast;ring_nf;exact le_rfl
  have hpad2 : (j:ℝ)+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W := by unfold N;push_cast;linarith
  have h := H N T hT j z hz hpad1 hpad2
  have hlaw : MeasurePreserving (Seg.env a) M P := @Seg.env_law N a (μ:Measure ℝᵒᵈ) hd
  change P.real E≤_
  exact (hlaw.measureReal_preimage hE.nullMeasurableSet).symm.le.trans ((measureReal_mono hsub).trans h)

#print axioms endpoint_upper_from_strip
end KpzJumpAudit.FiniteLPP
