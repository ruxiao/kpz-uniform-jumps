import JumpRelativeDirection
import JumpRayTail
import LPP.Paths.Influence

noncomputable section
open MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
namespace KpzJumpAudit

def edgeEnd (horizontal : Bool) (x : Site) : Site := if horizontal then east x else north x

def edgeDifference (ω : Environment) (horizontal : Bool) (x z : Site) : ℝ :=
  passageTo ω x z-passageTo ω (edgeEnd horizontal x) z

def wrongSet (horizontal : Bool) (c : ℝ) : Set ℝ :=
  if horizontal then Icc c 1 else Icc 0 c

theorem wrongSet_measurable (horizontal : Bool) (c : ℝ) : MeasurableSet (wrongSet horizontal c) := by
  cases horizontal <;> simp [wrongSet,measurableSet_Icc]

theorem edgeDifference_measurable (horizontal : Bool) (x z : Site) :
    Measurable (fun ω=>edgeDifference ω horizontal x z) :=
  (passageTo_measurable _ _).sub (passageTo_measurable _ _)

theorem edgeDifference_bounds (ω : Environment) (hω : ∀ w,ω w∈Icc (0:ℝ) 1)
    (horizontal : Bool) (x z : Site) (hyz : edgeEnd horizontal x≤z) :
    0≤edgeDifference ω horizontal x z ∧
      edgeDifference ω horizontal x z≤(relativeLength (edgeEnd horizontal x) z:ℝ)+1 := by
  let y := edgeEnd horizontal x
  have hxy : x≤y := by cases horizontal <;> simp [y,edgeEnd,east,north,Prod.le_def]
  have hxz := hxy.trans hyz
  unfold edgeDifference passageTo
  rw [dite_eq_left hxz,dite_eq_left hyz]
  have h1 := passage_mem_Icc hω hxz
  have h2 := passage_mem_Icc hω hyz
  refine ⟨sub_nonneg.mpr (passage_antitone_start (fun w=>(hω w).1) hxy hyz),?_⟩
  have hyl : layer y=layer x+1 := by cases horizontal <;> simp [y,edgeEnd,east,north,layer] <;> ring
  have hly := layer_mono hyz
  change _≤(relativeLength y z:ℝ)+1
  unfold relativeLength
  have he : (((layer z-layer y).toNat:ℕ):ℝ)=(layer z-layer y:ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0≤layer z-layer y from sub_nonneg.mpr hly)
  rw [he,Int.cast_sub]
  have hh : (layer y:ℝ)=(layer x:ℝ)+1 := by exact_mod_cast hyl
  rw [Int.cast_sub] at h1
  linarith only [h1.2,h2.1,hh]

theorem edge_upper_of_ray_order (s : State) (hu : ∀ w,Update w s)
    (horizontal : Bool) (x z : Site) (hyz : edgeEnd horizontal x≤z)
    (hord : if horizontal then Northwest (rayAt s (edgeEnd horizontal x) z) z
             else Northwest z (rayAt s (edgeEnd horizontal x) z)) :
    edgeDifference (weights s) horizontal x z ≤ increment s x (edgeEnd horizontal x) := by
  cases horizontal
  · simp only [edgeEnd, Bool.false_eq_true, if_false] at hyz hord ⊢
    have hxz : x≤z := (by simp [north,Prod.le_def] : x≤north x).trans hyz
    have hray : north x≤rayAt s (north x) z := (ray_prefix hu _ _).choose.le
    have hl := layer_rayAt hu (layer_mono hyz)
    change passageTo (weights s) x z-passageTo (weights s) (north x) z ≤ increment s x (north x)
    exact (vertical_monotone _ hl.symm hord.1 hxz hray).trans
      (ray_upper hu _ _ ((by simp [north,Prod.le_def] : x≤north x).trans hray))
  · simp only [edgeEnd,if_true] at hyz hord ⊢
    change passageTo (weights s) x z-passageTo (weights s) (east x) z ≤ increment s x (east x)
    exact left_ray_upper hu (by simp [Northwest,east]) ((by simp [east,Prod.le_def] : x≤east x).trans hyz) hord

/-- If the ray lies outside the wrong-direction interval and the
target has the required relative fraction, its increment dominates
the finite endpoint difference. -/
theorem edge_upper_good (s : State) (hu : ∀ w,Update w s)
    (horizontal : Bool) (x z : Site) (c : ℝ) (hyz : edgeEnd horizontal x≤z)
    (hn : 0<relativeLength (edgeEnd horizontal x) z)
    (hside : if horizontal then c≤((z.1-(edgeEnd horizontal x).1:ℤ):ℝ)/relativeLength (edgeEnd horizontal x) z
      else ((z.1-(edgeEnd horizontal x).1:ℤ):ℝ)/relativeLength (edgeEnd horizontal x) z≤c)
    (hgood : s∉rayWrong (edgeEnd horizontal x) (relativeLength (edgeEnd horizontal x) z) (wrongSet horizontal c)) :
    edgeDifference (weights s) horizontal x z ≤ increment s x (edgeEnd horizontal x) := by
  let y := edgeEnd horizontal x
  let n := relativeLength y z
  let r := ray s y n
  have hl : layer r=layer z := layer_rayAt hu (layer_mono hyz)
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hr := relative_fraction_ray_bounds s y n hn hu
  have hfr : ((r.1-y.1:ℤ):ℝ)/n ∉ wrongSet horizontal c := hgood
  apply edge_upper_of_ray_order s hu horizontal x z hyz
  cases horizontal
  · simp only [wrongSet, Bool.false_eq_true,if_false] at hfr hside ⊢
    have hfc : c<((r.1-y.1:ℤ):ℝ)/n := by
      by_contra! H
      exact hfr ⟨hr.1,H⟩
    have H := (div_le_div_iff_of_pos_right hnr).mp (hside.trans hfc.le)
    rw [Int.cast_sub,Int.cast_sub] at H
    have hcoord : z.1≤r.1 := by exact_mod_cast (show (z.1:ℝ)≤r.1 by linarith)
    change Northwest z r
    exact ⟨hcoord,by unfold layer at hl;omega⟩
  · simp only [wrongSet,if_true] at hfr hside ⊢
    have hfc : ((r.1-y.1:ℤ):ℝ)/n<c := by
      by_contra! H
      exact hfr ⟨H,hr.2⟩
    have H := (div_le_div_iff_of_pos_right hnr).mp (hfc.le.trans hside)
    rw [Int.cast_sub,Int.cast_sub] at H
    have hcoord : r.1≤z.1 := by exact_mod_cast (show (r.1:ℝ)≤z.1 by linarith)
    change Northwest r z
    exact ⟨hcoord,by unfold layer at hl;omega⟩

#print axioms edge_upper_good
end KpzJumpAudit
