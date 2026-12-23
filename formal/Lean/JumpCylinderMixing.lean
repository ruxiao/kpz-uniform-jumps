import JumpCylinderIndependence

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory Filter Topology LPP LPP.LowerTail
open scoped ENNReal symmDiff
namespace KpzJumpAudit

/-- For two finite-measure events, symmetric-difference mass controls
the difference of their probabilities. -/
theorem real_sub_le_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E F : Set Ω) :
    P.real E - P.real F ≤ P.real (E ∆ F) := by
  have hsub : E ⊆ F ∪ (E ∆ F) := by
    intro x hx
    by_cases h : x∈F
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hx,h⟩)
  have hh := (measure_mono hsub).trans (measure_union_le F (E ∆ F) (μ:=P))
  have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top P _,measure_ne_top P _⟩) hh
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hh'
  exact sub_le_iff_le_add'.mpr hh'

theorem real_abs_sub_le_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E F : Set Ω) :
    |P.real E - P.real F| ≤ P.real (E ∆ F) := by
  apply abs_le.mpr
  refine ⟨?_,real_sub_le_symmDiff P E F⟩
  have H := real_sub_le_symmDiff P F E
  rw [symmDiff_comm F E] at H
  linarith

theorem inter_symmDiff_subset {Ω : Type*} (E F A B : Set Ω) :
    (E∩F) ∆ (A∩B) ⊆ (E ∆ A) ∪ (F ∆ B) := by
  intro x hx
  simp only [Set.mem_symmDiff,Set.mem_union,Set.mem_inter_iff] at hx ⊢
  tauto

theorem real_abs_inter_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E F A B : Set Ω) :
    |P.real (E∩F) - P.real (A∩B)| ≤ P.real (E ∆ A)+P.real (F ∆ B) := by
  apply (real_abs_sub_le_symmDiff P _ _).trans
  have hh := (measure_mono (inter_symmDiff_subset E F A B)).trans
    (measure_union_le (E ∆ A) (F ∆ B) (μ:=P))
  have hh' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top P _,measure_ne_top P _⟩) hh
  rwa [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hh'

theorem real_abs_mul_sub_le (a b c d : ℝ) (hb : |b|≤1) (hc : |c|≤1) :
    |a*b-c*d|≤|a-c|+|b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  calc
    _ ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb)
        (mul_le_of_le_one_left (abs_nonneg _) hc)

def escapesFinite (z : ℕ→Site) : Prop :=
  ∀ S : Finset Site, ∀ᶠ n in atTop, z n∉S

theorem moving_halfTurn_event_mixing (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (E H : Set (Site→ℝ)) (hE : MeasurableSet E) (hH : MeasurableSet H)
    (z : ℕ→Site) (hz : escapesFinite z) :
    Tendsto (fun n=>(iid μ).real (E∩(halfTurn (z n) ⁻¹' H))) atTop
      (𝓝 ((iid μ).real E*(iid μ).real H)) := by
  let P := iid μ
  change Tendsto (fun n=>P.real (E∩(halfTurn (z n) ⁻¹' H))) atTop (𝓝 (P.real E*P.real H))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε/5
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨A,⟨hA,F,hF⟩,ha⟩ := finiteCylinder_approx P E hE (ENNReal.ofReal δ) (by simpa using hδ)
  obtain ⟨B,⟨hB,G,hG⟩,hb⟩ := finiteCylinder_approx P H hH (ENNReal.ofReal δ) (by simpa using hδ)
  have ha' : P.real (E ∆ A)<δ := by
    rw [symmDiff_comm E A]
    simpa [Measure.real,ENNReal.toReal_ofReal hδ.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).2 ha
  have hb' : P.real (H ∆ B)<δ := by
    rw [symmDiff_comm H B]
    simpa [Measure.real,ENNReal.toReal_ofReal hδ.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).2 hb
  have hprod : |P.real A*P.real B-P.real E*P.real H|≤P.real (E ∆ A)+P.real (H ∆ B) := by
    have hr (V : Set (Site→ℝ)) : |P.real V|≤1 := by
      rw [abs_of_nonneg (show 0≤P.real V from ENNReal.toReal_nonneg)]
      simpa [Measure.real] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) (prob_le_one (μ:=P) (s:=V))
    calc
      _ ≤ |P.real A-P.real E|+|P.real B-P.real H| := real_abs_mul_sub_le _ _ _ _ (hr B) (hr E)
      _ ≤ _ := by
        rw [abs_sub_comm (P.real A), abs_sub_comm (P.real B)]
        exact add_le_add (real_abs_sub_le_symmDiff P _ _) (real_abs_sub_le_symmDiff P _ _)
  filter_upwards [hz (F.biUnion (fun i=>G.image (fun j=>i+j)))] with n hn
  let r := halfTurn (z n)
  change dist (P.real (E∩(r ⁻¹' H))) _<ε
  have hmap : P.real ((r ⁻¹' H) ∆ (r ⁻¹' B))=P.real (H ∆ B) := by
    have he : ((r ⁻¹' H) ∆ (r ⁻¹' B))=r ⁻¹' (H ∆ B) := by
      ext x; rfl
    rw [he,Measure.real,Measure.real,(iid_halfTurn μ (z n)).measure_preimage (hH.symmDiff hB).nullMeasurableSet]
  have heq : P.real (A∩(r ⁻¹' B))=P.real A*P.real B := by
    simpa [P,r,Measure.real,ENNReal.toReal_mul] using congrArg ENNReal.toReal
      (moving_halfTurn_cylinder_independent μ A B hA hB F G hF hG (z n) hn)
  have hbound := real_abs_inter_sub_le P E (r ⁻¹' H) A (r ⁻¹' B)
  rw [heq,hmap] at hbound
  rw [Real.dist_eq]
  calc
    _ ≤ |P.real (E ∩ r ⁻¹' H)-P.real A*P.real B|+
      |P.real A*P.real B-P.real E*P.real H| := abs_sub_le _ _ _
    _ < ε := by dsimp [δ] at ha' hb'; linarith

#print axioms moving_halfTurn_event_mixing
end KpzJumpAudit
