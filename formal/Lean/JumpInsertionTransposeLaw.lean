import JumpInsertionPriceReflection
import LPP.Directional.ReflectBasic

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem uniform_Busemann_transpose_ae (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
    (B B' : BusemannField) (hB : BusemannLimit uniformWeights v B)
    (hB' : BusemannLimit uniformWeights (1-v) B') :
    ∀ᵐ ω ∂iid uniformWeights,∀ a b : Site,
       B (transposeWeights ω) a b=B' ω a.swap b.swap := by
  obtain ⟨z,hz⟩ := direction_exists hv
  have ha := (iid_transpose uniformWeights).quasiMeasurePreserving.ae hB
  filter_upwards [ha,hB'] with ω h1 h2
  intro a b
  have H := h1 a b z hz
  have H' := h2 a.swap b.swap (fun n=>(z n).swap) (swap_direction hz)
  simp_rw [passageTo_transpose] at H
  exact tendsto_nhds_unique H H'

theorem uniform_Busemann_transpose_variance (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
    (B B' : BusemannField) (hM : Measurable B)
    (hB : BusemannLimit uniformWeights v B) (hB' : BusemannLimit uniformWeights (1-v) B')
    (a b : Site) :
    variance (fun ω=>B ω a b) (iid uniformWeights)=
      variance (fun ω=>B' ω a.swap b.swap) (iid uniformWeights) := by
  have h : Measurable (fun ω=>B ω a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hM)
  have H := (iid_transpose uniformWeights).variance_fun_comp h.aemeasurable
  exact H.symm.trans (variance_congr ((uniform_Busemann_transpose_ae v hv B B' hB hB').mono
    fun ω h=>h a b))

theorem uniform_Busemann_antisymm_ae (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
    (B : BusemannField) (hB : BusemannLimit uniformWeights v B) :
    ∀ᵐ ω ∂iid uniformWeights,∀ a b : Site,B ω a b= -B ω b a := by
  obtain ⟨z,hz⟩ := direction_exists hv
  filter_upwards [hB] with ω H
  intro a b
  have A := H a b z hz
  have B' := (H b a z hz).neg
  simp only [neg_sub] at B'
  exact tendsto_nhds_unique A B'

#print axioms uniform_Busemann_transpose_variance
#print axioms uniform_Busemann_antisymm_ae
end KpzJumpAudit
