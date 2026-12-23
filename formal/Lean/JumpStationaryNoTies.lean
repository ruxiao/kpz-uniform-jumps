import LPP.Profile.Law
import LPP.LowerTail.Uniqueness

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory LPP LPP.Landscape LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit

theorem actual_row_pair_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : ℤ) (hij : i≠j) :
    MeasurePreserving (fun w : Row=>(w i,w j)) (rowLaw μ) (μ.prod μ) := by
  have h : iIndepFun (fun i (w : Row)=>w i) (rowLaw μ) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _=>measurable_pi_apply _)]
    change (rowLaw μ).map id=Measure.infinitePi (fun i=> (rowLaw μ).map (Function.eval i))
    rw [Measure.map_id]
    unfold rowLaw
    congr 1
    funext k
    exact ((measurePreserving_eval_infinitePi (fun _ : ℤ=>μ) k).map_eq).symm
  have h₁ := (h.indepFun hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),?_⟩
  rw [h₁]
  change ((Measure.infinitePi (fun _ : ℤ=>μ)).map (Function.eval i)).prod ((Measure.infinitePi (fun _ : ℤ=>μ)).map (Function.eval j))=μ.prod μ
  rw [(measurePreserving_eval_infinitePi (fun _ : ℤ=>μ) i).map_eq,(measurePreserving_eval_infinitePi (fun _ : ℤ=>μ) j).map_eq]

theorem actual_row_difference_no_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ,μ {x}=0) (i j : ℤ) (hij : i≠j) (c : ℝ) :
    ∀ᵐ w ∂rowLaw μ,w i-w j≠c := by
  have H : ∀ᵐ z ∂μ.prod μ,z.1-z.2≠c := by
    apply ae_iff.mpr
    change (μ.prod μ) {z : ℝ×ℝ | ¬z.1-z.2≠c}=0
    have he : {z : ℝ×ℝ | ¬z.1-z.2≠c}={z : ℝ×ℝ | z.1-z.2=c} := by ext z;simp
    rw [he]
    have hms : MeasurableSet {z : ℝ×ℝ | z.1-z.2=c} := measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
    rw [Measure.prod_apply hms]
    have hsec (x : ℝ) : {y : ℝ | (x,y)∈{z : ℝ×ℝ | z.1-z.2=c}}={x-c} := by
      ext y; simp only [Set.mem_setOf_eq,Set.mem_singleton_iff];constructor <;> intro H <;> linarith
    trans ∫⁻ x, (0:ℝ≥0∞) ∂μ
    · apply lintegral_congr
      intro x
      change μ {y : ℝ | (x,y)∈{z : ℝ×ℝ | z.1-z.2=c}}=0
      rw [hsec,hμ]
    · exact lintegral_zero
  exact (actual_row_pair_preserving μ i j hij).quasiMeasurePreserving.ae H

/-- Strict predecessor preference on the independent stationary
input/output pair. Fubini conditions only on the input, not on a
randomly selected winning path. -/
theorem stationary_updated_row_no_tie (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ,μ {x}=0) (ρ : Measure Row) [IsProbabilityMeasure ρ] (i : ℤ) :
    ∀ᵐ a ∂ρ.prod (rowLaw μ),update a.2 a.1 i ≠ update a.2 a.1 (i-1) := by
  apply ae_iff.mpr
  have he : {a : Row×Row | ¬update a.2 a.1 i≠update a.2 a.1 (i-1)}=
      {a : Row×Row | update a.2 a.1 i=update a.2 a.1 (i-1)} := by ext a;simp
  rw [he,Measure.prod_apply (measurableSet_eq_fun (by unfold update;fun_prop) (by unfold update;fun_prop))]
  trans ∫⁻ x, (0:ℝ≥0∞) ∂ρ
  · apply lintegral_congr
    intro h
    have HH := actual_row_difference_no_atoms μ hμ i (i-1) (by omega)
      (max (h (i-1-1)) (h (i-1))-max (h (i-1)) (h i))
    have hh := ae_iff.mp HH
    have hs : {w : Row | (h,w)∈{a : Row×Row | update a.2 a.1 i=update a.2 a.1 (i-1)}}=
      {w : Row | ¬w i-w (i-1)≠max (h (i-1-1)) (h (i-1))-max (h (i-1)) (h i)} := by
      ext w
      simp only [Set.mem_setOf_eq,not_not,update]
      constructor <;> intro H <;> linarith only [H]
    change (rowLaw μ) {w : Row | (h,w)∈{a : Row×Row | update a.2 a.1 i=update a.2 a.1 (i-1)}}=0
    rw [hs]
    exact hh
  · exact lintegral_zero

/-- Every parent in every layer of the actual stationary field has
strict preference, from nonatomic fresh noise and invariance. -/
theorem stationary_profile_no_tie {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ x : ℝ,μ {x}=0) {ν : ProbabilityMeasure State} {v : ℝ}
    (hν : RecoveringLaw (iidLaw μ) ν) (hv : v∈Ioo (0:ℝ) 1) (hl : DirectionalLimit ν v) :
    ∀ᵐ s ∂(ν:Measure State),∀ t i : ℤ,H t s i≠H t s (i-1) := by
  rw [ae_all_iff]
  intro t
  rw [ae_all_iff]
  intro i
  have Htie := (pinned_W_preserving hν hv hl (show t-1<t by omega)).quasiMeasurePreserving.ae
    (stationary_updated_row_no_tie μ hμ (pinnedLaw ν) i)
  filter_upwards [Htie,pinned_update hν] with s hs hupdate
  have H₁ := congrFun (hupdate t) i
  have H₂ := congrFun (hupdate t) (i-1)
  change H t s i-H t s 0=update (W t s) (pinned (t-1) s) i-update (W t s) (pinned (t-1) s) 0 at H₁
  change H t s (i-1)-H t s 0=update (W t s) (pinned (t-1) s) (i-1)-update (W t s) (pinned (t-1) s) 0 at H₂
  intro he
  apply hs
  change update (W t s) (pinned (t-1) s) i=update (W t s) (pinned (t-1) s) (i-1)
  linarith

#print axioms actual_row_difference_no_atoms
#print axioms stationary_profile_no_tie
end KpzJumpAudit
