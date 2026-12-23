module

public import LPP.Tube.Deviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite cover of the tilted starting interval, p. 48

At most `2L` widths are lost to the slope change over the original rows.
Translate the interval of possible starts to the nonnegative axis, scale
by the width and round down to choose the center of a reference line.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Tube

variable {m : ℤ} {w : ℕ} {ν ρ L c : ℝ}

private theorem position_close (hm : 0 < m)
    (hline : |(m:ℝ)*ν - m*ρ| ≤ L*w) (v : Site) (hl : 0 ≤ v.2) (hu : v.2 < 2*m) :
    |position ν v - position ρ v| ≤ 2*L*w := by
  have h₀ : 0 ≤ (v.2 : ℝ) := by exact_mod_cast hl
  have h₁ : (v.2 : ℝ) ≤ 2*m := by exact_mod_cast hu.le
  have h₂ : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
  calc
    _ = |ν - ρ| * (v.2 : ℝ) := by
      rw [abs_sub_comm, show position ρ v - position ν v = (ν - ρ)*v.2 by unfold position; ring,
        abs_mul, abs_of_nonneg h₀]
    _ ≤ |ν - ρ| * (2*m) := mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
    _ = 2 * |(m:ℝ)*ν - m*ρ| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg h₂]
      ring
    _ ≤ _ := by linarith only [hline]

private theorem starting_cover {R x γ : ℝ} (hw : 0 < w) (hx : |x - γ| ≤ R*w) :
    ∃ i ∈ Finset.range (⌊2*R⌋₊ + 1),
      |x - (γ + ((i:ℝ) - R)*w)| ≤ w ∧ |γ + ((i:ℝ) - R)*w - γ| ≤ R*w := by
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  let y := (x - γ + R*w) / w
  have hy : 0 ≤ y := div_nonneg (by linarith only [abs_le.mp hx]) hw'.le
  have hy' : y ≤ 2*R := (div_le_iff₀ hw').mpr (by linarith only [abs_le.mp hx])
  refine ⟨⌊y⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hy')), ?_, ?_⟩
  · have hl := (le_div_iff₀ hw').mp (Nat.floor_le hy)
    have hu := (div_lt_iff₀ hw').mp (Nat.lt_floor_add_one y)
    rw [abs_le]
    constructor <;> linarith only [hl, hu, hw']
  · have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌊y⌋₊) hw'.le
    have hu := mul_le_mul_of_nonneg_right ((Nat.floor_le hy).trans hy') hw'.le
    rw [abs_le]
    constructor <;> linarith only [hl,hu]

/-- Covering the deviation event for the new slope by tests at the old slope. -/
theorem deviation_cover (hm : 0 < m) (hw : 0 < w) (hc : 0 < c)
    (hline : |(m:ℝ)*ν - m*ρ| ≤ L*w) (p q A γ z : ℝ) :
    deviation m ρ γ w p q A c z ⊆
      ⋃ i ∈ Finset.range (⌊2*(2*L+1)⌋₊ + 1),
        deviation m ν (γ + ((i:ℝ) - (2*L+1))*w) w p q A c (z - c*(4*L+1)) := by
  rintro ω ⟨b,hl,hu,hx,v,hv,hs⟩
  have hd := position_close hm hline b.start hl (b.path.le.2.trans_lt hu)
  have hb : |position ν b.start - γ| ≤ (2*L+1)*w := by
    exact (abs_sub_le _ (position ρ b.start) _).trans
      ((add_le_add hd hx).trans_eq (by ring))
  obtain ⟨i,hi,hb',hγ⟩ := starting_cover hw hb
  let γ' := γ + ((i:ℝ) - (2*L+1))*w
  refine mem_iUnion₂.mpr ⟨i,hi,b,hl,hu,hb',v,hv,?_⟩
  obtain ⟨d,e,-⟩ := hv
  have hd' := position_close hm hline v (hl.trans d.le.2) (e.le.2.trans_lt hu)
  have hv' : |position ρ v - γ| ≤ |position ν v - γ'| + (4*L+1)*w := by
    rw [abs_sub_comm] at hd'
    have h₁ := abs_sub_le (position ρ v) (position ν v) γ
    have h₂ := abs_sub_le (position ν v) γ' γ
    change |γ' - γ| ≤ _ at hγ
    linarith only [h₁,h₂,hd',hγ]
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have hc' : c * |position ρ v - γ| / w ≤ c * |position ν v - γ'| / w + c*(4*L+1) := by
    rw [div_le_iff₀ hw', add_mul, div_mul_cancel₀ _ hw'.ne']
    linarith only [mul_le_mul_of_nonneg_left hv' hc.le]
  change z - c*(4*L+1) < b.score ω p q / A + c * |position ν v - γ'| / w
  linarith only [hs,hc']

end LPP.Tube
