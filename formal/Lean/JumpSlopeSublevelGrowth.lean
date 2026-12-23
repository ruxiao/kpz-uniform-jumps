import JumpShapeWidth
import JumpSlopeActualGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

theorem deficit_continuousOn (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) (d : ℝ) :
    ContinuousOn (shapeDeficit μ d) (Icc (0:ℝ) 1) :=
  (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub (continuousOn_simplex hμ)

theorem deficit_deriv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : deriv (shapeDeficit μ d) x=d-deriv (simplex μ) x := by
  have hs := (simplex_regular hμ).1 x hx
  have hlin : DifferentiableAt ℝ (fun y : ℝ=>intercept (simplex μ) d+d*y) x :=
    (differentiableAt_const _).add (differentiableAt_id.const_mul d)
  have h1 : deriv (shapeDeficit μ d) x=deriv (fun y=>intercept (simplex μ) d+d*y) x-deriv (simplex μ) x := by
    exact deriv_sub hlin hs
  rw [h1,deriv_const_add,deriv_const_mul_id]

theorem deficitSet_ordConnected (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) (d s : ℝ) :
    OrdConnected (deficitSet μ d s) := by
  refine (convex_iff_ordConnected.mp ?_)
  intro x hx y hy a b ha hb hab
  rcases deficit_convex μ hμ d x y a b hx.1 hy.1 ha hb hab with ⟨hmem,hf⟩
  simp only [smul_eq_mul]
  refine ⟨hmem,hf.trans ?_⟩
  have H := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
  rw [←add_mul,hab,one_mul] at H
  exact H

/-- Actual derivative control over two nested sublevels implies
additive width growth 2s/M. The level endpoints are constructed by
IVT; MVT applies on a segment contained in the larger convex sublevel. -/
theorem deficit_width_additive_growth (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d s M : ℝ) (hs : 0<s) (hM : 0<M)
    (h0 : 2*s<shapeDeficit μ d 0) (h1 : 2*s<shapeDeficit μ d 1)
    (hder : ∀ x∈deficitSet μ d (2*s),x∈Ioo (0:ℝ) 1 → |deriv (simplex μ) x-d|≤M) :
    deficitWidth μ d s+2*s/M≤deficitWidth μ d (2*s) := by
  let f := shapeDeficit μ d
  have hf := deficit_continuousOn μ hμ d
  have hconn := deficitSet_ordConnected μ hμ d (2*s)
  have hmvt (u v : ℝ) (hu : u∈deficitSet μ d (2*s)) (hv : v∈deficitSet μ d (2*s)) (huv : u<v) :
      |f v-f u|≤M*(v-u) := by
    have hsub : Icc u v⊆Icc (0:ℝ) 1 :=
      fun x hx=>⟨hu.1.1.trans hx.1,hx.2.trans hv.1.2⟩
    have hdif : DifferentiableOn ℝ f (Ioo u v) := by
      intro x hx
      have hxI : x∈Ioo (0:ℝ) 1 := ⟨hu.1.1.trans_lt hx.1,hx.2.trans_le hv.1.2⟩
      exact (((differentiableAt_const _).add (differentiableAt_id.const_mul d)).sub
        ((simplex_regular hμ).1 x hxI)).differentiableWithinAt
    obtain ⟨w,hw,H⟩ := exists_deriv_eq_slope f huv (hf.mono hsub) hdif
    have hwi : w∈Ioo (0:ℝ) 1 := ⟨hu.1.1.trans_lt hw.1,hw.2.trans_le hv.1.2⟩
    have hws : w∈deficitSet μ d (2*s) := hconn.out hu hv ⟨hw.1.le,hw.2.le⟩
    have HM := hder w hws hwi
    change deriv (shapeDeficit μ d) w=(f v-f u)/(v-u) at H
    rw [deficit_deriv μ hμ d w hwi] at H
    rw [abs_sub_comm, H,abs_div,abs_of_pos (sub_pos.mpr huv)] at HM
    exact (div_le_iff₀ (sub_pos.mpr huv)).mp HM
  have extendLeft (x : ℝ) (hx : x∈deficitSet μ d s) :
      ∃ u∈deficitSet μ d (2*s),u≤x ∧ s/M≤x-u := by
    have hsub : Icc (0:ℝ) x⊆Icc (0:ℝ) 1 :=
      fun _ h=>⟨h.1,h.2.trans hx.1.2⟩
    have hmem : 2*s∈Icc (f x) (f 0) := ⟨by have := hx.2;change f x≤s at this;linarith,h0.le⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hx.1.1 (hf.mono hsub) hmem
    have hu' : u∈deficitSet μ d (2*s) := ⟨hsub hu,he.le⟩
    have hux : u<x := lt_of_le_of_ne hu.2 (by intro h;rw [h] at he;have := hx.2;change f x≤s at this;linarith)
    have hx' : x∈deficitSet μ d (2*s) := ⟨hx.1,hx.2.trans (by linarith)⟩
    have H := hmvt u x hu' hx' hux
    have hh : s≤|f x-f u| := by change f u=2*s at he;rw [he];have := hx.2;change f x≤s at this;exact (by linarith : s≤-(f x-2*s)).trans (neg_le_abs _)
    exact ⟨u,hu',hu.2,(div_le_iff₀ hM).2 (by simpa [mul_comm] using hh.trans H)⟩
  have extendRight (x : ℝ) (hx : x∈deficitSet μ d s) :
      ∃ v∈deficitSet μ d (2*s),x≤v ∧ s/M≤v-x := by
    have hsub : Icc x (1:ℝ)⊆Icc (0:ℝ) 1 :=
      fun _ h=>⟨hx.1.1.trans h.1,h.2⟩
    have hmem : 2*s∈Icc (f x) (f 1) := ⟨by have := hx.2;change f x≤s at this;linarith,h1.le⟩
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hx.1.2 (hf.mono hsub) hmem
    have hv' : v∈deficitSet μ d (2*s) := ⟨hsub hv,he.le⟩
    have hxv : x<v := lt_of_le_of_ne hv.1 (by intro h;rw [←h] at he;have := hx.2;change f x≤s at this;linarith)
    have hx' : x∈deficitSet μ d (2*s) := ⟨hx.1,hx.2.trans (by linarith)⟩
    have H := hmvt x v hx' hv' hxv
    have hh : s≤|f v-f x| := by change f v=2*s at he;rw [he];have := hx.2;change f x≤s at this;exact (by linarith : s≤2*s-f x).trans (le_abs_self _)
    exact ⟨v,hv',hv.1,(div_le_iff₀ hM).2 (by simpa [mul_comm] using hh.trans H)⟩
  have Hordered (x y : ℝ) (hx : x∈deficitSet μ d s) (hy : y∈deficitSet μ d s) (hxy : x≤y) :
      y-x+2*s/M≤deficitWidth μ d (2*s) := by
    obtain ⟨u,hu,hux,hl⟩ := extendLeft x hx
    obtain ⟨v,hv,hyv,hr⟩ := extendRight y hy
    have H := distance_le_deficitWidth μ d (2*s) v u hv hu
    rw [abs_of_nonneg (by linarith)] at H
    rw [show 2*s/M=2*(s/M) by ring]
    linarith only [H,hl,hr]
  have H := deficitWidth_le μ hμ d s (deficitWidth μ d (2*s)-2*s/M) hs.le (by
    intro x hx y hy
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have := Hordered x y hx hy h
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have := Hordered y x hy hx h
      linarith)
  linarith

#print axioms deficit_width_additive_growth
end KpzJumpAudit.FiniteLPP
