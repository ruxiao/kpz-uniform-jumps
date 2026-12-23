import JumpActualTraceShift
import JumpActualTiltFamily
import JumpExplicitWindowPadding

set_option maxHeartbeats 1000000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def paddedTraceBad {ι : Type*} {Bm : ℝ} (slope : ι→ℝ)
  (f : ∀ j,UniformTilt Bm (slope j)) (i c W T : ℕ) (v b d A D S : ℝ) : Set Environment :=
  {ω | ∃ j,∃ x : ℕ,i+c≤ x ∧ x≤ i+c+W ∧
    let F := fun t=>(f j).profile t ω
    ¬((∀ u w : ℕ,u≤ T→w≤ T→ |((backTrace F (T-u) T x:ℝ)-v*u)-
      ((backTrace F (T-w) T x:ℝ)-v*w)|≤ D) ∧
      |actualTraceScore ω F b d T T x|/A≤ S)}

def traceWindowBad {ι : Type*} {Bm : ℝ} (slope : ι→ℝ)
  (f : ∀ k,UniformTilt Bm (slope k)) (j t : ℤ) (W T : ℕ) (v b d A D S : ℝ) : Set Environment :=
  {ω | ∃ k,∃ x : ℤ,j≤ x ∧ x≤ j+W ∧
    let F := fun q=>(f k).profile q ω
    ¬((∀ u w : ℕ,u≤ T→w≤ T→ |((backTrace F (T-u) t x:ℝ)-v*u)-
      ((backTrace F (T-w) t x:ℝ)-v*w)|≤ D) ∧
      |actualTraceScore ω F b d T t x|/A≤ S)}

theorem actual_trace_window_translate {ι : Type*} [Countable ι] {Bm : ℝ} (slope : ι→ℝ)
  (f : ∀ k, UniformTilt Bm (slope k)) (i c W T : ℕ) (j t : ℤ) (v b d A D S : ℝ) :
  (LPP.iid LPP.uniformWeights).real (traceWindowBad slope f j t W T v b d A D S) ≤
  (LPP.iid LPP.uniformWeights).real (paddedTraceBad slope f i c W T v b d A D S) := by
  let μ := LPP.iid LPP.uniformWeights
  let a : ℤ := j-((i:ℤ)+c)
  let q : ℤ := t-(T:ℤ)
  let g := LPP.translate (-(LPP.site a q))
  let E := paddedTraceBad slope f i c W T v b d A D S
  have hp := LPP.iid_translate LPP.uniformWeights (-(LPP.site a q))
  have htr : ∀ᵐ ω ∂μ, ∀ k n s x,
      backTrace (fun z=>(f k).profile z (g ω)) n s x+a=
      backTrace (fun z=>(f k).profile z ω) n (s+q) (x+a) := by
    rw [ae_all_iff]
    intro k
    exact actual_trace_shift (uniform_contact_interior (slope k)) (f k).buse a q
  have hsc : ∀ᵐ ω ∂μ, ∀ k n s x,
      actualTraceScore (g ω) (fun z=>(f k).profile z (g ω)) b d n s x=
      actualTraceScore ω (fun z=>(f k).profile z ω) b d n (s+q) (x+a) := by
    rw [ae_all_iff]
    intro k
    exact (actual_trace_score_shift (uniform_contact_interior (slope k)) (f k).buse a q).mono
      (fun ω H n s x=>H n s x b d)
  have hsub : traceWindowBad slope f j t W T v b d A D S ≤ᵐ[μ] g ⁻¹' toMeasurable μ E := by
    filter_upwards [htr,hsc] with ω HT HS hω
    obtain ⟨k,x,hx,hx',hbad⟩ := hω
    obtain ⟨y,hy,hy',he⟩ := int_window_preimage i c W j x hx hx'
    have he' : (y:ℤ)+a=x := he
    have ht : (T:ℤ)+q=t := by dsimp [q]; ring
    apply subset_toMeasurable μ E
    change g ω∈paddedTraceBad slope f i c W T v b d A D S
    refine ⟨k,y,hy,hy',?_⟩
    dsimp only
    intro H
    apply hbad
    rcases H with ⟨Hd,Hs⟩
    constructor
    · intro u w hu hw
      have H1 := HT k (T-u) T y
      have H2 := HT k (T-w) T y
      rw [ht,he'] at H1 H2
      have H1' : (backTrace (fun z=>(f k).profile z (g ω)) (T-u) T y:ℝ)+a=
          (backTrace (fun z=>(f k).profile z ω) (T-u) t x:ℝ) := by exact_mod_cast H1
      have H2' : (backTrace (fun z=>(f k).profile z (g ω)) (T-w) T y:ℝ)+a=
          (backTrace (fun z=>(f k).profile z ω) (T-w) t x:ℝ) := by exact_mod_cast H2
      rw [←H1',←H2']
      convert Hd u w hu hw using 2 <;> ring
    · have HH := HS k T T y
      rw [ht,he'] at HH
      rw [←HH]
      exact Hs
  have heq : μ (g ⁻¹' toMeasurable μ E)=μ E := by
    rw [hp.measure_preimage (measurableSet_toMeasurable μ E).nullMeasurableSet,measure_toMeasurable]
  have hh := measure_mono_ae hsub
  rw [heq] at hh
  exact ENNReal.toReal_mono (measure_ne_top μ E) hh

#print axioms actual_trace_window_translate
end KpzJumpAudit.FiniteLPP
