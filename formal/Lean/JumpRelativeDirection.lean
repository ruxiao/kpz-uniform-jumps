import LPP.Directional.Proposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
open MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
namespace KpzJumpAudit

def relativeLength (a z : Site) : ℕ := (layer z-layer a).toNat

theorem relativeLength_atTop {v : ℝ} {z : ℕ→Site} (hv : v∈Ioo (0:ℝ) 1)
    (hz : InDirection v z) (a : Site) :
    Tendsto (fun n=>relativeLength a (z n)) atTop atTop := by
  refine tendsto_atTop.2 fun b=>?_
  filter_upwards [hz.eventually_le hv 0,hz.1.eventually (eventually_ge_atTop ((b:ℝ)+(layer a:ℝ)))] with n h0 hn
  have he : lengthOne (z n)=(layer (z n):ℝ) := by
    simp [lengthOne,layer,abs_of_nonneg (by exact_mod_cast h0.1 : 0≤((z n).1:ℝ)),
      abs_of_nonneg (by exact_mod_cast h0.2 : 0≤((z n).2:ℝ))]
  rw [he] at hn
  have hh : (b:ℤ)+layer a≤layer (z n) := by exact_mod_cast hn
  unfold relativeLength
  omega

theorem relative_fraction_tendsto {v : ℝ} {z : ℕ→Site} (hv : v∈Ioo (0:ℝ) 1)
    (hz : InDirection v z) (a : Site) :
    Tendsto (fun n=>((z n).1-a.1:ℤ)/(relativeLength a (z n):ℝ)) atTop (𝓝 v) := by
  have h1 := hz.2.fst_nhds.sub ((tendsto_const_nhds (x:=(a.1:ℝ))).div_atTop hz.1)
  rw [sub_zero] at h1
  have h2 := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(layer a:ℝ))).div_atTop hz.1)
  rw [sub_zero] at h2
  have H := h1.div h2 (by norm_num : (1:ℝ)≠0)
  rw [div_one] at H
  apply H.congr'
  filter_upwards [hz.eventually_le hv 0,hz.eventually_le hv a,hz.1.eventually (eventually_gt_atTop 0)] with n h0 ha hn
  have he : lengthOne (z n)=(layer (z n):ℝ) := by
    simp [lengthOne,layer,abs_of_nonneg (by exact_mod_cast h0.1 : 0≤((z n).1:ℝ)),
      abs_of_nonneg (by exact_mod_cast h0.2 : 0≤((z n).2:ℝ))]
  have ha' : 0≤layer (z n)-layer a := sub_nonneg.mpr (layer_mono ha)
  have hN : (relativeLength a (z n):ℝ)=((layer (z n)-layer a:ℤ):ℝ) := by
    unfold relativeLength
    exact_mod_cast Int.toNat_of_nonneg ha'
  change (((z n).1:ℝ)/lengthOne (z n)-(a.1:ℝ)/lengthOne (z n))/(1-(layer a:ℝ)/lengthOne (z n))=((z n).1-a.1:ℤ)/(relativeLength a (z n):ℝ)
  rw [hN,Int.cast_sub,← sub_div,← div_self hn.ne',← sub_div,div_div_div_cancel_right₀ hn.ne',he,Int.cast_sub]

theorem relative_fraction_ray_bounds (s : State) (a : Site) (n : ℕ) (hn : 0<n)
    (hu : ∀ x,Update x s) :
    ((ray s a n).1-a.1:ℤ)/(n:ℝ)∈Icc (0:ℝ) 1 := by
  have H := (recovering_ray hu a).nonneg n
  have H' := (recovering_ray hu a).length n
  change 0≤(ray s a n).1-a.1 ∧ 0≤(ray s a n).2-a.2 at H
  change (ray s a n).1-a.1+((ray s a n).2-a.2)=n at H'
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  refine ⟨div_nonneg (by exact_mod_cast H.1) hnr.le,(div_le_one hnr).mpr ?_⟩
  exact_mod_cast (show (ray s a n).1-a.1≤(n:ℤ) by omega)

#print axioms relative_fraction_tendsto
end KpzJumpAudit
