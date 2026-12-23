import LPP.Directional.BracketCross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit

/-- Choose targets on exactly the same antidiagonal for all
directions, rather than independently rounded two coordinates. -/
def layerTarget (v : ℝ) (n : ℕ) : Site := site (⌊(n:ℝ)*v⌋₊ : ℤ) n

theorem layerTarget_direction (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    InDirection v (layerTarget v) := by
  have H (n : ℕ) : ⌊(n:ℝ)*v⌋₊≤n := by
    have h := (Nat.floor_le (show 0≤(n:ℝ)*v from mul_nonneg (Nat.cast_nonneg _) hv.1.le)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hv.2.le (show 0≤(n:ℝ) by positivity)] : (n:ℝ)*v≤n)
    exact_mod_cast h
  have hx (n : ℕ) : 0≤((layerTarget v n).1:ℝ) := by unfold layerTarget site;positivity
  have hy (n : ℕ) : 0≤((layerTarget v n).2:ℝ) := by
    unfold layerTarget site
    push_cast
    exact sub_nonneg.mpr (by exact_mod_cast H n)
  have hn (n : ℕ) : lengthOne (layerTarget v n)=(n:ℝ) := by
    unfold lengthOne
    rw [abs_of_nonneg (hx n),abs_of_nonneg (hy n)]
    unfold layerTarget site
    push_cast
    ring
  refine ⟨?_,?_⟩
  · simpa only [hn] using tendsto_natCast_atTop_atTop (R:=ℝ)
  have hx' : Tendsto (fun n : ℕ=>((layerTarget v n).1:ℝ)/lengthOne (layerTarget v n)) atTop (𝓝 v) := by
    simp only [hn]
    simp only [layerTarget,site,Int.cast_natCast]
    exact floor_ratio hv.1.le
  refine hx'.prodMk_nhds ?_
  have h : Tendsto (fun n : ℕ=>1-((layerTarget v n).1:ℝ)/lengthOne (layerTarget v n)) atTop (𝓝 (1-v)) := tendsto_const_nhds.sub hx'
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn0
  rw [hn]
  simp only [layerTarget,site,Int.cast_sub,Int.cast_natCast]
  field_simp

theorem layerTarget_Northwest {v w : ℝ} (hvw : v≤w) (n : ℕ) :
    Northwest (layerTarget v n) (layerTarget w n) := by
  have hh : ⌊(n:ℝ)*v⌋₊≤⌊(n:ℝ)*w⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hvw (by positivity))
  unfold Northwest layerTarget site
  change (⌊(n:ℝ)*v⌋₊:ℤ)≤(⌊(n:ℝ)*w⌋₊:ℤ) ∧ (n:ℤ)-(⌊(n:ℝ)*w⌋₊:ℤ)≤(n:ℤ)-(⌊(n:ℝ)*v⌋₊:ℤ)
  exact ⟨by exact_mod_cast hh,by omega⟩

/-- On their common iid probability space, the two directional
limits inherit the exact planar order of finite passage differences. -/
theorem actual_busemann_order {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v w : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hvw : v≤w)
    {B C : BusemannField} (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C) :
    ∀ᵐ ω ∂iid μ, ∀ x y : Site,Northwest x y→C ω x y≤B ω x y := by
  filter_upwards [hB,hC] with ω HB HC
  intro x y hxy
  have h₁ := HC x y (layerTarget w) (layerTarget_direction w hw)
  have h₂ := HB x y (layerTarget v) (layerTarget_direction v hv)
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [(layerTarget_direction w hw).eventually_le hw x,
    (layerTarget_direction v hv).eventually_le hv y] with n hx hy
  exact passage_difference_antitone ω hxy (layerTarget_Northwest hvw n) hx hy

#print axioms layerTarget_direction
#print axioms actual_busemann_order
end KpzJumpAudit
