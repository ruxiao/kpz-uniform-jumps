module

public import LPP.Shape.Contacts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The length of a shape sublevel interval, pp. 30 and 47–48

The deficit is `ψₚ(x) = p x + q(p) - G(x)`. Its sublevels in the positive
half-line are compact intervals when the label is above the mean. Length is
Lebesgue measure, including at level zero where the contacts form the sublevel.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p s t x y : ℝ}

def deficitSublevel (μ : Measure ℝ) [IsProbabilityMeasure μ] (p s : ℝ) : Set ℝ :=
  {x | 0 ≤ x ∧ deficit μ p x ≤ s}

/-- The quantity `ℓₚ(s)` of the manuscript. -/
def sublevelLength (μ : Measure ℝ) [IsProbabilityMeasure μ] (p s : ℝ) : ℝ :=
  volume.real (deficitSublevel μ p s)

theorem crossSection_monotoneOn (hμ : ConditionB μ) : MonotoneOn (crossSection μ) (Ici 0) := by
  intro x hx y _ hxy
  have h₁ : (0 : ℝ × ℝ) ≤ (x, 1) := ⟨hx, zero_le_one⟩
  have h₂ : (0 : ℝ × ℝ) ≤ (y - x, 0) := ⟨sub_nonneg.mpr hxy, le_rfl⟩
  simpa only [crossSection, Prod.mk_add_mk, add_sub_cancel, add_zero] using
    (le_add_of_nonneg_right (realShape_mem hμ h₂).1).trans (realShape_add hμ h₁ h₂)

theorem deficit_convex (hμ : ConditionB μ) (p : ℝ) :
    ConvexOn ℝ (Ici 0) (deficit μ p) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  have hc := (crossSection_concave hμ).2 hx hy ha hb hab
  unfold deficit
  simp only [smul_eq_mul] at hc ⊢
  linarith only [hc, congrArg (· * price μ p) hab]

theorem deficitSublevel_convex (hμ : ConditionB μ) (p s : ℝ) :
    Convex ℝ (deficitSublevel μ p s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    ((deficit_convex hμ p).2 hx.1 hy.1 ha hb hab).trans ?_⟩
  simp only [smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)

include hμ hp

theorem deficit_nonneg (hx : 0 ≤ x) : 0 ≤ deficit μ p x := by
  unfold deficit
  linarith only [le_price hμ hp hx]

theorem deficitSublevel_zero : deficitSublevel μ p 0 = contacts μ p := by
  ext x
  exact ⟨fun hx => ⟨hx.1, hx.2.antisymm (deficit_nonneg hμ hp hx.1)⟩,
    fun hx => ⟨hx.1, hx.2.le⟩⟩

theorem deficitSublevel_compact (s : ℝ) : IsCompact (deficitSublevel μ p s) := by
  have hc : ContinuousOn (deficit μ p) (Ici 0) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).sub
      (continuousOn_crossSection hμ)
  obtain ⟨q, hq, hqp⟩ := exists_between hp
  refine (isCompact_Icc (a := 0) (b := (s + price μ q - price μ p) / (p - q))).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Iic (a := s))) ?_
  intro x hx
  refine ⟨hx.1, (le_div_iff₀ (sub_pos.mpr hqp)).mpr ?_⟩
  have ht : deficit μ p x ≤ s := hx.2
  unfold deficit at ht
  linarith only [ht, le_price hμ hq hx.1]

theorem deficitSublevel_interval (hs : 0 ≤ s) :
    ∃ a b : ℝ, a ≤ b ∧ deficitSublevel μ p s = Icc a b ∧ sublevelLength μ p s = b - a := by
  let S := deficitSublevel μ p s
  obtain ⟨ρ, hρ⟩ := contacts_nonempty hμ hp
  have hn : S.Nonempty := ⟨ρ, hρ.1, hρ.2.le.trans hs⟩
  have hc := deficitSublevel_compact hμ hp s
  have ha := hc.sInf_mem hn
  have hb := hc.sSup_mem hn
  have hl : sInf S ≤ sSup S := csInf_le hc.bddBelow hb
  have he : S = Icc (sInf S) (sSup S) :=
    Subset.antisymm (fun _ h => ⟨csInf_le hc.bddBelow h, le_csSup hc.bddAbove h⟩)
      ((deficitSublevel_convex hμ p s).ordConnected.out ha hb)
  exact ⟨_, _, hl, he, (congrArg volume.real he).trans (Real.volume_real_Icc_of_le hl)⟩

theorem sublevelLength_mono : Monotone (sublevelLength μ p) := by
  intro s t hst
  exact measureReal_mono (fun _ hx => ⟨hx.1, hx.2.trans hst⟩)
    ((deficitSublevel_compact hμ hp t).measure_lt_top.ne)

theorem sub_le_sublevelLength (hx : x ∈ deficitSublevel μ p s)
    (hy : y ∈ deficitSublevel μ p s) : y - x ≤ sublevelLength μ p s := by
  have h := measureReal_mono (μ := volume) ((deficitSublevel_convex hμ p s).ordConnected.out hx hy)
    (deficitSublevel_compact hμ hp s).measure_lt_top.ne
  rw [Real.volume_real_Icc] at h
  exact (le_max_left _ _).trans h

/-- Contract an interval toward a contact, multiplying its length by `t`. -/
theorem sublevelLength_scale (hs : 0 ≤ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * sublevelLength μ p s ≤ sublevelLength μ p (t * s) := by
  obtain ⟨ρ, hρ⟩ := contacts_nonempty hμ hp
  have hf (x : ℝ) (hx : x ∈ deficitSublevel μ p s) :
      t * x + (1 - t) * ρ ∈ deficitSublevel μ p (t * s) := by
    have hn := sub_nonneg.mpr ht.2
    have hc := (deficit_convex hμ p).2 hx.1 hρ.1 ht.1 hn (add_sub_cancel ..)
    simp only [smul_eq_mul, hρ.2, mul_zero, add_zero] at hc
    exact ⟨add_nonneg (mul_nonneg ht.1 hx.1) (mul_nonneg hn hρ.1),
      hc.trans (mul_le_mul_of_nonneg_left hx.2 ht.1)⟩
  obtain ⟨a, b, hab, he, hl⟩ := deficitSublevel_interval hμ hp hs
  have ha := hf a (he.symm ▸ left_mem_Icc.mpr hab)
  have hb := hf b (he.symm ▸ right_mem_Icc.mpr hab)
  rw [hl]
  linarith only [sub_le_sublevelLength hμ hp ha hb]

theorem sublevelLength_double (hs : 0 ≤ s) :
    sublevelLength μ p (2 * s) ≤ 2 * sublevelLength μ p s := by
  have h := sublevelLength_scale hμ hp (s := 2 * s) (t := 1 / 2)
    (by positivity) (by constructor <;> norm_num)
  rw [show 1 / 2 * (2 * s) = s by ring] at h
  linarith only [h]

/-- Rightward displacement from a contact costs at most `p` per unit. -/
theorem sublevelLength_lower (hs : 0 ≤ s) : s / p ≤ sublevelLength μ p s := by
  obtain ⟨ρ, hρ⟩ := contacts_nonempty hμ hp
  have hp' : 0 < p :=
    lt_of_le_of_lt ((realShape_mem hμ (z := (1, 0)) ⟨zero_le_one, le_rfl⟩).1.trans_eq
      (realShape_unit hμ)) hp
  have hle : ρ ≤ ρ + s / p := le_add_of_nonneg_right (div_nonneg hs hp'.le)
  have hx : ρ ∈ deficitSublevel μ p s := ⟨hρ.1, hρ.2.le.trans hs⟩
  have hy : ρ + s / p ∈ deficitSublevel μ p s := by
    refine ⟨hρ.1.trans hle, ?_⟩
    have he := (crossSection_monotoneOn hμ) hρ.1 (hρ.1.trans hle) hle
    rw [deficit, price_at_contact hρ, mul_add, mul_div_cancel₀ _ hp'.ne']
    linarith only [he]
  simpa using sub_le_sublevelLength hμ hp hx hy

end LPP.Shape
