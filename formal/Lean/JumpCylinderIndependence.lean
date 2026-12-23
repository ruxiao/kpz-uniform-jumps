import JumpCylinderApprox
import LPP.LowerTail.DoubleSplit
import Mathlib.Probability.Independence.InfinitePi
noncomputable section
open Classical MeasureTheory Set ProbabilityTheory Filter Topology LPP LPP.LowerTail
open scoped ENNReal
namespace KpzJumpAudit

def dependsOn (E : Set (Site → ℝ)) (F : Finset Site) : Prop :=
  ∀ ω ω', (∀ i∈F,ω i=ω' i)→(ω∈E↔ω'∈E)

def fillWindow (F : Finset Site) (u : F→ℝ) : (Site → ℝ) :=
  fun k=>if h : k∈F then u ⟨k,h⟩ else 0

theorem fillWindow_measurable (F : Finset Site) : Measurable (fillWindow F) := by
  apply measurable_pi_iff.mpr
  intro k
  unfold fillWindow
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem cylinder_restrict (E : Set (Site → ℝ)) (F : Finset Site) (h : dependsOn E F) :
    E=(fun ω (i:F)=>ω i.val) ⁻¹' ((fillWindow F) ⁻¹' E) := by
  ext ω
  apply h
  intro i hi
  simp [fillWindow,hi]

theorem disjoint_cylinders_independent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (E H : Set (Site → ℝ)) (hE : MeasurableSet E) (hH : MeasurableSet H)
    (F G : Finset Site) (hF : dependsOn E F) (hG : dependsOn H G) (hd : Disjoint F G) :
    (iid μ) (E∩H)=(iid μ) E*(iid μ) H := by
  have hii : iIndepFun (fun i : Site=>fun ω : (Site → ℝ)=>ω i) (iid μ) :=
    iIndepFun_infinitePi (X:=fun i ω=>ω) (fun _=>measurable_id)
  have hi := hii.indepFun_finset F G hd (fun i=>measurable_pi_apply i)
  rw [cylinder_restrict E F hF,cylinder_restrict H G hG]
  exact hi.measure_inter_preimage_eq_mul (fillWindow F ⁻¹' E) (fillWindow G ⁻¹' H) ((fillWindow_measurable F) hE) ((fillWindow_measurable G) hH)

theorem halfTurn_cylinder_support (H : Set (Site → ℝ)) (G : Finset Site) (hG : dependsOn H G) (z : Site) :
    dependsOn ((halfTurn z) ⁻¹' H) (G.image (fun i=>z-i)) := by
  intro ω ω' hw
  apply hG
  intro i hi
  exact hw (z-i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

theorem moving_halfTurn_cylinder_independent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (E H : Set (Site → ℝ)) (hE : MeasurableSet E) (hH : MeasurableSet H)
    (F G : Finset Site) (hF : dependsOn E F) (hG : dependsOn H G) (z : Site)
    (hz : z∉ F.biUnion (fun i=>G.image (fun j=>i+j))) :
    (iid μ) (E∩(halfTurn z ⁻¹' H))=(iid μ) E*(iid μ) H := by
  have hd : Disjoint F (G.image (fun i=>z-i)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hj
    apply hz
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨j,hj,by rw [←he,sub_add_cancel]⟩⟩
  have H' := disjoint_cylinders_independent μ E (halfTurn z ⁻¹' H) hE
    ((iid_halfTurn μ z).measurable hH) F _ hF (halfTurn_cylinder_support H G hG z) hd
  rw [(iid_halfTurn μ z).measure_preimage hH.nullMeasurableSet] at H'
  exact H'

#print axioms disjoint_cylinders_independent
#print axioms moving_halfTurn_cylinder_independent
end KpzJumpAudit
