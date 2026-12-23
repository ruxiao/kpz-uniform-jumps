import JumpActualTiltState
import Mathlib.Tactic.Positivity

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

theorem translated_layerTarget_direction (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) (z : Site) :
    InDirection v (fun n=>layerTarget v n+z) := by
  have hx : Tendsto (fun n : ℕ=>((layerTarget v n).1:ℝ)/n) atTop (𝓝 v) := by
    simpa [layerTarget,site] using floor_ratio hv.1.le
  have hy : Tendsto (fun n : ℕ=>((layerTarget v n).2:ℝ)/n) atTop (𝓝 (1-v)) := by
    refine (tendsto_const_nhds.sub hx).congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    simp only [layerTarget,site,Int.cast_sub,Int.cast_natCast,sub_div]
    field_simp
  have hx' : Tendsto (fun n : ℕ=>(((layerTarget v n+z).1:ℤ):ℝ)/n) atTop (𝓝 v) := by
    simpa [Prod.fst_add,Int.cast_add,add_div] using hx.add (tendsto_const_div_atTop_nhds_zero_nat (z.1:ℝ))
  have hy' : Tendsto (fun n : ℕ=>(((layerTarget v n+z).2:ℤ):ℝ)/n) atTop (𝓝 (1-v)) := by
    simpa [Prod.snd_add,Int.cast_add,add_div] using hy.add (tendsto_const_div_atTop_nhds_zero_nat (z.2:ℝ))
  have hsum := hx'.add hy'
  rw [show v+(1-v)=1 by ring] at hsum
  have hnorm : Tendsto (fun n=>lengthOne (layerTarget v n+z)/n) atTop (𝓝 1) := by
    refine hsum.congr' ?_
    filter_upwards [(layerTarget_direction v hv).eventually_le hv (-z)] with n hn
    have hpos : (0:Site)≤layerTarget v n+z := by
      have H := add_le_add hn (le_refl z)
      simpa using H
    unfold lengthOne
    rw [abs_of_nonneg (by exact_mod_cast hpos.1),abs_of_nonneg (by exact_mod_cast hpos.2),add_div]
  refine ⟨?_,?_⟩
  · refine (Tendsto.pos_mul_atTop zero_lt_one hnorm (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  · have H := (hx'.div hnorm one_ne_zero).prodMk_nhds (hy'.div hnorm one_ne_zero)
    simp only [div_one] at H
    refine H.congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    exact Prod.ext (div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn) _ _)
      (div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn) _ _)

theorem passageTo_translate (z : Site) (ω : Environment) (x y : Site) :
    passageTo (translate z ω) x y=passageTo ω (x+z) (y+z) := by
  unfold passageTo
  by_cases h : x≤y
  · have h' : x+z≤y+z := add_le_add h le_rfl
    rw [dif_pos h,dif_pos h',passage_translate]
  · have h' : ¬x+z≤y+z := by
      intro he
      exact h ((add_le_add_iff_right z).mp he)
    rw [dif_neg h,dif_neg h']

/-- Exact translation covariance of actual directional Busemann fields
on the common iid environment, not just their marginal stationary laws. -/
theorem actual_busemann_translate {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) {B : BusemannField} (hB : BusemannLimit μ v B) (z : Site) :
    ∀ᵐ ω ∂iid μ,∀ x y : Site,B (translate z ω) x y=B ω (x+z) (y+z) := by
  filter_upwards [hB,(iid_translate μ z).quasiMeasurePreserving.ae hB] with ω H H'
  intro x y
  have h₁ := H' x y (layerTarget v) (layerTarget_direction v hv)
  have h₂ := H (x+z) (y+z) (fun n=>layerTarget v n+z) (translated_layerTarget_direction v hv z)
  refine tendsto_nhds_unique (h₁.congr fun n=>?_) h₂
  rw [passageTo_translate,passageTo_translate]

#print axioms actual_busemann_translate
end KpzJumpAudit
