import JumpActualGenericTiltData
import JumpTiltOrderedAnchors

noncomputable section
open Classical MeasureTheory Set Real LPP LPP.Shape LPP.Landscape LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- The actual iid common two-endpoint barrier on a COUNTABLE tilt
family. The probability bound has no factor depending on mesh size. -/
theorem actual_generic_tilt_common_barrier (C D α : ℝ) (hC : 0<C) (hD : 0<D) (hα : 0<α) :
    ∃ c K : ℝ,0<c ∧ 0<K ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] (d : ι→ℝ)
      (f : ∀ j,ActualTiltData μ C (d j)) (lo hi : ι) (d₀ ε : ℝ) (t i : ℤ)
      (w : ℕ) (A z : ℝ),0<w→Real.sqrt (w:ℝ)≤D*A→1≤z→0≤ε→
      (∀ j,(f j).v≤(f lo).v ∧ (f hi).v≤(f j).v)→
      |d lo-d₀|≤ε*A/w→|d hi-d₀|≤ε*A/w→
      (iid μ).real
        {ω | ∃ (k : ι) (j : ℤ),
          z*A+(α+ε)*A/w*|(j:ℝ)-i| < |(f k).profile t ω j-(f k).profile t ω i-d₀*((j:ℝ)-i)|}≤
          K*Real.exp (-c*Real.sqrt z) := by
  obtain ⟨c,K,hc,hK,H⟩ := actual_tilt_data_endpoint_barrier C D α hC hD hα
  refine ⟨c,2*K,hc,by positivity,?_⟩
  intro μ instμ ι inst d f lo hi d₀ ε t i w A z hw hwA hz hε hd hlo hhi
  have hA : 0<A := pos_of_mul_pos_right ((Real.sqrt_pos.mpr (by exact_mod_cast hw : (0:ℝ)<w)).trans_le hwA) hD.le
  let E (k : ι) := {ω | ∃ j : ℤ,z*A+α*A/w*|(j:ℝ)-i|<
    |(f k).profile t ω j-(f k).profile t ω i-d k*((j:ℝ)-i)|}
  let M := iid μ
  have horder (k : ι) : ∀ᵐ ω ∂M,
      ∀ j : ℤ, (f lo).profile t ω (j+1)-(f lo).profile t ω j≤(f k).profile t ω (j+1)-(f k).profile t ω j ∧
        (f k).profile t ω (j+1)-(f k).profile t ω j≤(f hi).profile t ω (j+1)-(f hi).profile t ω j := by
    filter_upwards [actual_tilt_data_pair (f lo) (f k) (hd k).1,actual_tilt_data_pair (f k) (f hi) (hd k).2]
      with ω hl hh j
    exact ⟨hl t j,hh t j⟩
  have Horder : ∀ᵐ ω ∂M,∀ k j,
      (f lo).profile t ω (j+1)-(f lo).profile t ω j≤(f k).profile t ω (j+1)-(f k).profile t ω j ∧
        (f k).profile t ω (j+1)-(f k).profile t ω j≤(f hi).profile t ω (j+1)-(f hi).profile t ω j := by
    rw [ae_all_iff]
    exact horder
  have hsub : ∀ᵐ ω ∂M,ω∈{ω | ∃ (k : ι) (j : ℤ),
      z*A+(α+ε)*A/w*|(j:ℝ)-i| < |(f k).profile t ω j-(f k).profile t ω i-d₀*((j:ℝ)-i)|}→ω∈E lo∪E hi := by
    filter_upwards [Horder] with ω Hord hω
    by_contra! hb
    have hb' : ω∉E lo ∧ ω∉E hi := by simpa only [mem_union,not_or] using hb
    obtain ⟨k,j,hj⟩ := hω
    have Hlo (j : ℤ) : |(f lo).profile t ω j-(f lo).profile t ω i-d lo*((j:ℝ)-i)|≤z*A+α*A/w*|(j:ℝ)-i| :=
      le_of_not_gt fun h=>hb'.1 ⟨j,h⟩
    have Hhi (j : ℤ) : |(f hi).profile t ω j-(f hi).profile t ω i-d hi*((j:ℝ)-i)|≤z*A+α*A/w*|(j:ℝ)-i| :=
      le_of_not_gt fun h=>hb'.2 ⟨j,h⟩
    have H := tilt_common_anchor_barrier d₀ (d lo) (d hi) A w α ε z 1 hA (by exact_mod_cast hw) hε hα.le
      ((f lo).profile t ω) ((f k).profile t ω) ((f hi).profile t ω) i hlo hhi
      (fun j=>(Hord k j).1) (fun j=>(Hord k j).2)
      (by simpa using Hlo) (by simpa using Hhi) j
    exact (not_lt_of_ge (by simpa using H)) hj
  have h := ENNReal.toReal_mono (measure_ne_top M (E lo∪E hi)) (measure_mono_ae hsub)
  apply h.trans
  calc
    _≤M.real (E lo)+M.real (E hi) := measureReal_union_le _ _
    _≤K*Real.exp (-c*Real.sqrt z)+K*Real.exp (-c*Real.sqrt z) :=
      add_le_add (H μ (d lo) (f lo) t i w A z hw hwA hz) (H μ (d hi) (f hi) t i w A z hw hwA hz)
    _=_ := by ring

#print axioms actual_generic_tilt_common_barrier
end KpzJumpAudit.FiniteLPP
