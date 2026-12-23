import JumpSlopeSublevelGrowth

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- A bound on the derivative on the s-sublevel forces a symmetric
interval of radius s/M about every contact to lie inside that
sublevel. No curvature assumption or symmetry of the shape. -/
theorem contact_radius_in_sublevel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d s M v : ℝ) (hs : 0<s) (hM : 0<M)
    (hv : v∈Icc (0:ℝ) 1) (hv0 : shapeDeficit μ d v=0)
    (h0 : s<shapeDeficit μ d 0) (h1 : s<shapeDeficit μ d 1)
    (hder : ∀ x∈deficitSet μ d s,x∈Ioo (0:ℝ) 1 → |deriv (simplex μ) x-d|≤M) :
    Icc (v-s/M) (v+s/M) ⊆ deficitSet μ d s := by
  let f := shapeDeficit μ d
  have hf := deficit_continuousOn μ hμ d
  have hconn := deficitSet_ordConnected μ hμ d s
  have hmvt (u w : ℝ) (hu : u∈deficitSet μ d s) (hw : w∈deficitSet μ d s) (huw : u<w) :
      |f w-f u|≤M*(w-u) := by
    have hsub : Icc u w⊆Icc (0:ℝ) 1 :=
      fun x hx=>⟨hu.1.1.trans hx.1,hx.2.trans hw.1.2⟩
    have hdif : DifferentiableOn ℝ f (Ioo u w) := by
      intro x hx
      have hxI : x∈Ioo (0:ℝ) 1 := ⟨hu.1.1.trans_lt hx.1,hx.2.trans_le hw.1.2⟩
      exact (((differentiableAt_const _).add (differentiableAt_id.const_mul d)).sub
        ((simplex_regular hμ).1 x hxI)).differentiableWithinAt
    obtain ⟨y,hy,H⟩ := exists_deriv_eq_slope f huw (hf.mono hsub) hdif
    have hyi : y∈Ioo (0:ℝ) 1 := ⟨hu.1.1.trans_lt hy.1,hy.2.trans_le hw.1.2⟩
    have hys : y∈deficitSet μ d s := hconn.out hu hw ⟨hy.1.le,hy.2.le⟩
    have HM := hder y hys hyi
    change deriv (shapeDeficit μ d) y=(f w-f u)/(w-u) at H
    rw [deficit_deriv μ hμ d y hyi] at H
    rw [abs_sub_comm,H,abs_div,abs_of_pos (sub_pos.mpr huw)] at HM
    exact (div_le_iff₀ (sub_pos.mpr huw)).mp HM
  have hvl : v∈deficitSet μ d s := ⟨hv,by rw [hv0]; exact hs.le⟩
  have hsubL : Icc (0:ℝ) v⊆Icc (0:ℝ) 1 := fun _ h=>⟨h.1,h.2.trans hv.2⟩
  have hsubR : Icc v (1:ℝ)⊆Icc (0:ℝ) 1 := fun _ h=>⟨hv.1.trans h.1,h.2⟩
  have hls : s∈Icc (f v) (f 0) := ⟨by change shapeDeficit μ d v≤s;rw [hv0];exact hs.le,h0.le⟩
  have hrs : s∈Icc (f v) (f 1) := ⟨by change shapeDeficit μ d v≤s;rw [hv0];exact hs.le,h1.le⟩
  obtain ⟨l,hl,hfl⟩ := intermediate_value_Icc' hv.1 (hf.mono hsubL) hls
  obtain ⟨r,hr,hfr⟩ := intermediate_value_Icc hv.2 (hf.mono hsubR) hrs
  have hl' : l∈deficitSet μ d s := ⟨hsubL hl,hfl.le⟩
  have hr' : r∈deficitSet μ d s := ⟨hsubR hr,hfr.le⟩
  have hlv : l<v := lt_of_le_of_ne hl.2 (by intro h;rw [h] at hfl;change shapeDeficit μ d v=s at hfl;rw [hv0] at hfl;linarith)
  have hvr : v<r := lt_of_le_of_ne hr.1 (by intro h;rw [←h] at hfr;change shapeDeficit μ d v=s at hfr;rw [hv0] at hfr;linarith)
  have Hl := hmvt l v hl' hvl hlv
  have Hr := hmvt v r hvl hr' hvr
  change f v=0 at hv0
  change f l=s at hfl
  change f r=s at hfr
  rw [hv0,hfl,zero_sub,abs_neg,abs_of_pos hs] at Hl
  rw [hv0,hfr,sub_zero,abs_of_pos hs] at Hr
  have hLeft := (div_le_iff₀ hM).2 (by simpa [mul_comm] using Hl)
  have hRight := (div_le_iff₀ hM).2 (by simpa [mul_comm] using Hr)
  intro y hy
  exact hconn.out hl' hr' ⟨by linarith [hy.1],by linarith [hy.2]⟩

#print axioms contact_radius_in_sublevel
end KpzJumpAudit.FiniteLPP
