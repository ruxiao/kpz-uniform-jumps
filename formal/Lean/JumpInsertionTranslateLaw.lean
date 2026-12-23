import JumpInsertionTransposeLaw

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem passageTo_translate_actual (ω : Site→ℝ) (a b k : Site) :
    passageTo (translate k ω) a b=passageTo ω (a+k) (b+k) := by
  by_cases h : a≤b
  · have hh : a+k≤b+k := add_le_add h le_rfl
    rw [passageTo,dite_eq_left h,passageTo,dite_eq_left hh,passage_translate]
  · have hh : ¬a+k≤b+k := by
      intro H
      apply h
      exact ⟨by have H1:=H.1; change a.1+k.1≤b.1+k.1 at H1; omega,
        by have H2:=H.2; change a.2+k.2≤b.2+k.2 at H2; omega⟩
    simp [passageTo,h,hh]

theorem uniform_Busemann_translate_ae (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
    (B : BusemannField) (hB : BusemannLimit uniformWeights v B) (k : Site) :
    ∀ᵐ ω ∂iid uniformWeights,∀ a b : Site,
       B (translate k ω) a b=B ω (a+k) (b+k) := by
  obtain ⟨z,hz⟩ := direction_exists hv
  have ha := (iid_translate uniformWeights k).quasiMeasurePreserving.ae hB
  have hz' : InDirection v (fun n=>z n+k) := by
    simpa only [sub_neg_eq_add] using direction_sub_const hv hz (-k)
  filter_upwards [ha,hB] with ω h1 h2
  intro a b
  have H := h1 a b z hz
  have H' := h2 (a+k) (b+k) (fun n=>z n+k) hz'
  simp_rw [passageTo_translate_actual] at H
  exact tendsto_nhds_unique H H'

theorem uniform_Busemann_translate_variance (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
    (B : BusemannField) (hM : Measurable B) (hB : BusemannLimit uniformWeights v B)
    (a b k : Site) :
    variance (fun ω=>B ω a b) (iid uniformWeights)=
      variance (fun ω=>B ω (a+k) (b+k)) (iid uniformWeights) := by
  have h : Measurable (fun ω=>B ω a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hM)
  have H := (iid_translate uniformWeights k).variance_fun_comp h.aemeasurable
  exact H.symm.trans (variance_congr ((uniform_Busemann_translate_ae v hv B hB k).mono
    fun ω h=>h a b))

theorem uniform_Busemann_variance_neg_displacement (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
    (B : BusemannField) (hM : Measurable B) (hB : BusemannLimit uniformWeights v B) (a : Site) :
    variance (fun ω=>B ω 0 (-a)) (iid uniformWeights)=
      variance (fun ω=>B ω 0 a) (iid uniformWeights) := by
  have H := uniform_Busemann_translate_variance v hv B hM hB 0 (-a) a
  simp only [zero_add,neg_add_cancel] at H
  exact H.trans ((variance_congr ((uniform_Busemann_antisymm_ae v hv B hB).mono
    fun ω h=>h a 0)).trans variance_fun_neg)

#print axioms uniform_Busemann_variance_neg_displacement
end KpzJumpAudit
