import JumpReachableLaw
import JumpInsertionContinuity

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

def restrictReach (r u : ℤ) (ω : Site→ℝ) (v : Reach r u) : ℝ := ω v.val

def liftReach (r u : ℤ) (ω : Reach r u→ℝ) (v : Site) : ℝ :=
  if h : (0:Site)≤v ∨ rightSource r u≤v then ω ⟨v,h⟩ else 0

theorem restrictReach_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (r u : ℤ) :
    MeasurePreserving (restrictReach r u) (iid μ) (Measure.infinitePi fun _ : Reach r u=>μ) :=
  ⟨Measurable.of_eval fun _=>measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : Site=>μ) Subtype.val_injective⟩

theorem liftReach_measurable (r u : ℤ) : Measurable (liftReach r u) := by
  apply Measurable.of_eval
  intro v
  unfold liftReach
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem restrictReach_passage (r u : ℤ) (ω : Site→ℝ) (a b : Site)
    (ha : (0:Site)≤a ∨ rightSource r u≤a) :
    passageTo (liftReach r u (restrictReach r u ω)) a b=passageTo ω a b := by
  by_cases h : a≤b
  · have H := pricedPathScore_congr_rectangle (liftReach r u (restrictReach r u ω)) ω 0 a b
      (fun v hv _ _=>by
        have hr : (0:Site)≤v ∨ rightSource r u≤v := ha.imp (fun h=>h.trans hv) (fun h=>h.trans hv)
        simp [liftReach,restrictReach,hr])
    simpa [pricedPathScore,passageTo,h,WithBot.coe_inj] using H
  · simp [passageTo,h]

def eventuallyPositiveLimit {Ω : Type*} (f : ℕ→Ω→ℝ) (ω : Ω) : ℝ :=
  if ∃ N : ℕ,∀ n≥N,0<f n ω then 1 else 0

theorem eventuallyPositiveLimit_measurable {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ→Ω→ℝ) (hf : ∀ n,Measurable (f n)) :
    Measurable (eventuallyPositiveLimit f) := by
  have he : {ω | ∃ N : ℕ,∀ n≥N,0<f n ω}=⋃ N : ℕ,⋂ n : ℕ,⋂ (_ : N≤n),{ω | 0<f n ω} := by
    ext ω; simp
  apply Measurable.ite
  · change MeasurableSet {ω | ∃ N : ℕ,∀ n≥N,0<f n ω}
    rw [he]
    exact MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n=>MeasurableSet.iInter fun _=>
      measurableSet_lt measurable_const (hf n)
  · exact measurable_const
  · exact measurable_const

theorem eventuallyPositiveLimit_abs_le {Ω : Type*} (f : ℕ→Ω→ℝ) (ω : Ω) :
    |eventuallyPositiveLimit f ω|≤1 := by unfold eventuallyPositiveLimit; split <;> simp

/-- Any a.s. binary stabilization in an actual iid cone remains valid
after its coherent predictable reads from the original array. -/
theorem transfer_stabilization (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (f : ℕ→(Reach r u→ℝ)→ℝ) (hf : ∀ n,Measurable (f n))
    (h : ∀ᵐ ω ∂iid μ, ∃ N : ℕ,∀ n≥N,positiveTest (f n (restrictReach r u ω))=
      positiveTest (f N (restrictReach r u ω))) :
    TendstoInMeasure (iid μ) (fun n ω=>positiveTest (f n (reachOutput p r u hr hu ω))) atTop
      (fun ω=>eventuallyPositiveLimit f (reachOutput p r u hr hu ω)) := by
  let E := {ρ | ∃ N : ℕ,∀ n≥N,positiveTest (f n ρ)=positiveTest (f N ρ)}
  have he : MeasurableSet E := by
    have H : E=⋃ N : ℕ,⋂ n : ℕ,⋂ (_ : N≤n),{ρ | positiveTest (f n ρ)=positiveTest (f N ρ)} := by
      ext ρ; simp [E]
    rw [H]
    exact MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n=>MeasurableSet.iInter fun _=>
      measurableSet_eq_fun (positiveTest_measurable.comp (hf n)) (positiveTest_measurable.comp (hf N))
  have Hnull : (Measure.infinitePi fun _ : Reach r u=>μ) Eᶜ=0 := by
    rw [←(restrictReach_preserving μ r u).measure_preimage he.compl.nullMeasurableSet]
    rw [ae_iff] at h
    exact h
  have Hae : ∀ᵐ ω ∂iid μ,reachOutput p r u hr hu ω ∈ E := by
    rw [ae_iff]
    exact ((reachable_iid_law μ p r u hr hu).measure_preimage he.compl.nullMeasurableSet).trans Hnull
  apply tendstoInMeasure_of_tendsto_ae (fun n=>
    (positiveTest_measurable.comp ((hf n).comp (reachOutput_measurable p r u hr hu))).aestronglyMeasurable)
  filter_upwards [Hae] with ω hω
  rcases hω with ⟨N,hN⟩
  let ρ := reachOutput p r u hr hu ω
  by_cases hpos : 0<f N ρ
  · have h1 : ∀ n≥N,0<f n ρ := by
      intro n hn
      have H := hN n hn
      change positiveTest (f n ρ)=positiveTest (f N ρ) at H
      by_contra! hneg
      simp [positiveTest,hpos,hneg] at H
    have hlimit : eventuallyPositiveLimit f ρ=1 := by simp [eventuallyPositiveLimit,show ∃ k,∀ n≥k,0<f n ρ from ⟨N,h1⟩]
    rw [show eventuallyPositiveLimit f (reachOutput p r u hr hu ω)=1 from hlimit]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : positiveTest (f N ρ)=1 := by simp [positiveTest,hpos]
    exact hh.symm.trans (hN n hn).symm
  · have hno : ¬ ∃ k,∀ n≥k,0<f n ρ := by
      rintro ⟨k,hk⟩
      have hp := hk (max N k) (le_max_right _ _)
      have hh := hN (max N k) (le_max_left _ _)
      change positiveTest (f (max N k) ρ)=positiveTest (f N ρ) at hh
      simp [positiveTest,hp,hpos] at hh
    have hlimit : eventuallyPositiveLimit f ρ=0 := by simp [eventuallyPositiveLimit,hno]
    rw [show eventuallyPositiveLimit f (reachOutput p r u hr hu ω)=0 from hlimit]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : positiveTest (f N ρ)=0 := by simp [positiveTest,hpos]
    exact hh.symm.trans (hN n hn).symm

#print axioms restrictReach_passage
#print axioms transfer_stabilization
end KpzJumpAudit
