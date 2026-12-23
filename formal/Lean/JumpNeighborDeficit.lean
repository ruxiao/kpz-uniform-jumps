import JumpUniformContactRadius

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Tilt to a nearby supporting slope. The intercept difference
is controlled by the separation of actual contact points. -/
theorem deficit_tilt_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d e v w x : ℝ) (hv : v∈Icc (0:ℝ) 1) (hw : w∈Icc (0:ℝ) 1)
    (hv0 : shapeDeficit μ d v=0) (hw0 : shapeDeficit μ e w=0) :
    shapeDeficit μ e x≤shapeDeficit μ d x+|e-d| * (|x-v|+|w-v|) := by
  have H := deficit_nonnegative μ hμ d w hw
  have h₁ : (e-d)*(x-v)≤|e-d| * |x-v| := by
    rw [←abs_mul]
    exact le_abs_self _
  have h₂ : (d-e)*(w-v)≤|e-d| * |w-v| := by
    rw [abs_sub_comm e d,←abs_mul]
    exact le_abs_self _
  unfold shapeDeficit at *
  nlinarith only [H,hv0,hw0,h₁,h₂]

/-- A nearby contact yields a comparison of the entire deficit
sublevel, not just of one preferred endpoint. -/
theorem neighboring_deficit_inclusion (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d e v w s r M : ℝ) (hs : 0≤s) (hr : 0≤r) (hM : 0≤M)
    (hv : v∈Icc (0:ℝ) 1) (hw : w∈Icc (0:ℝ) 1)
    (hv0 : shapeDeficit μ d v=0) (hw0 : shapeDeficit μ e w=0)
    (hd : |e-d|≤M) (hslope : |w-v|≤r) :
    deficitSet μ d s ⊆ deficitSet μ e (s+M*(deficitWidth μ d s+r)) := by
  intro x hx
  have hvS : v∈deficitSet μ d s := ⟨hv,by rw [hv0];exact hs⟩
  have hX := distance_le_deficitWidth μ d s x v hx hvS
  have hpos : 0≤deficitWidth μ d s := (abs_nonneg _).trans hX
  refine ⟨hx.1,?_⟩
  exact (deficit_tilt_upper μ hμ d e v w x hv hw hv0 hw0).trans
    (add_le_add hx.2 (mul_le_mul hd (add_le_add hX hslope) (by positivity) hM))

theorem neighboring_amplitude_lower (X C D : ℝ)
    (hX : 0<X) (hC : 0<C) (hD : 1≤D) (h : C≤X^2*max 1 (D/X)) :
    min 1 (C/D)≤X := by
  by_contra! H
  have h1 : X<1 := H.trans_le (min_le_left _ _)
  have h2 : X<C/D := H.trans_le (min_le_right _ _)
  have hD' : 0<D := by linarith
  have hm : 1≤D/X := (le_div_iff₀ hX).2 (by linarith)
  rw [max_eq_right hm] at h
  have he : X^2*(D/X)=D*X := by field_simp
  rw [he] at h
  have H' := (lt_div_iff₀ hD').1 h2
  nlinarith

#print axioms deficit_tilt_upper
#print axioms neighboring_deficit_inclusion
#print axioms neighboring_amplitude_lower
end KpzJumpAudit.FiniteLPP
