module

public import LPP.Directional.BracketContacts
public import LPP.Stationary.Existence
import Mathlib.Tactic.Linarith

/-!
# Approaching the whole contact interval, p. 51

A terminal approaches the contact interval if its layer tends to infinity and
its horizontal fraction enters every open neighborhood of the interval.
Recovery gives exactly this property for every ray, with no restriction on
the starting site. The fraction uses absolute coordinates, whereas the
accumulation directions of Lemma 3.1 are defined from displacements.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Directional
open Stationary Shape Landscape

def stepFraction (z : Site) : ℝ := (z.1 : ℝ) / layer z

def contactFilter (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) : Filter Site :=
  comap layer atTop ⊓ comap stepFraction (𝓝ˢ (simplexContacts μ (Shape.slope μ p)))

/-- The simultaneous pointwise conclusions needed from the law in Lemma 3.1. -/
def DirectedState (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (s : State) : Prop :=
  (∀ x, Update x s) ∧ ∀ γ, RecoveringPath s γ → ∀ z, AccumulationDirection γ z →
    0 < z.2 ∧ ∃ ρ ∈ contacts μ p, z = z.2 • (ρ, (1:ℝ))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p v : ℝ} {s : State} {γ : ℕ → Site}

theorem layer_contact (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    Tendsto layer (contactFilter μ p) atTop :=
  tendsto_comap.mono_left inf_le_left

theorem fraction_contact (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    Tendsto stepFraction (contactFilter μ p) (𝓝ˢ (simplexContacts μ (Shape.slope μ p))) :=
  tendsto_comap.mono_left inf_le_right

theorem eventually_fraction {S : Set ℝ} (hS : IsOpen S)
    (hs : simplexContacts μ (Shape.slope μ p) ⊆ S) :
    ∀ᶠ z in contactFilter μ p, stepFraction z ∈ S :=
  (fraction_contact μ p).eventually_mem (hS.mem_nhdsSet.mpr hs)

theorem tendsto_contact_of_direction (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hv : v ∈ simplexContacts μ (Shape.slope μ p)) {z : ℕ → Site} (hz : InDirection v z) :
    Tendsto z atTop (contactFilter μ p) := by
  have he : ∀ᶠ n in atTop, lengthOne (z n) = (layer (z n) : ℝ) := by
    filter_upwards [hz.eventually_le (simplex_contact_interior hμ hp hv) 0] with n hn
    simp only [lengthOne, layer, Int.cast_add, abs_of_nonneg
      (by exact_mod_cast (show 0 ≤ (z n).1 from hn.1) : 0 ≤ ((z n).1:ℝ)), abs_of_nonneg
      (by exact_mod_cast (show 0 ≤ (z n).2 from hn.2) : 0 ≤ ((z n).2:ℝ))]
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr
    ((tendsto_intCast_atTop_iff (R := ℝ)).mp (hz.1.congr' he)), ?_⟩
  refine tendsto_comap_iff.mpr ((hz.2.fst_nhds.congr' ?_).mono_right (nhds_le_nhdsSet hv))
  filter_upwards [he] with n hn
  simp only [Function.comp_apply, stepFraction, hn]

theorem eventually_reachable (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (x : Site) :
    ∀ᶠ z in contactFilter μ p, x ≤ z := by
  obtain ⟨a,ha⟩ := (simplex_contacts_compact hμ hp).exists_isLeast
    (simplex_contacts_nonempty hμ hp)
  obtain ⟨b,hb⟩ := (simplex_contacts_compact hμ hp).exists_isGreatest
    (simplex_contacts_nonempty hμ hp)
  obtain ⟨c,hc,hca⟩ := exists_between (simplex_contact_interior hμ hp ha.1).1
  obtain ⟨d,hbd,hd⟩ := exists_between (simplex_contact_interior hμ hp hb.1).2
  have hl := (tendsto_intCast_atTop_atTop (R := ℝ)).comp (layer_contact μ p)
  have h₁ := Tendsto.pos_mul_atTop hc tendsto_const_nhds hl
  have h₂ := Tendsto.pos_mul_atTop (sub_pos.mpr hd) tendsto_const_nhds hl
  have hu : simplexContacts μ (Shape.slope μ p) ⊆ Ioo c d :=
    fun _ ht => ⟨hca.trans_le (ha.2 ht), (hb.2 ht).trans_lt hbd⟩
  filter_upwards [eventually_fraction isOpen_Ioo hu, hl.eventually (eventually_gt_atTop 0),
    h₁.eventually (eventually_ge_atTop (x.1 : ℝ)),
    h₂.eventually (eventually_ge_atTop (x.2 : ℝ))] with z hz hpos hx hy
  have hlt := (lt_div_iff₀ hpos).mp hz.1
  have hgt := (div_lt_iff₀ hpos).mp hz.2
  refine ⟨Int.cast_le.mp (hx.trans hlt.le), (Int.cast_le (R := ℝ)).mp ?_⟩
  simp only [Function.comp_apply, layer, Int.cast_add] at hy hgt
  linarith only [hy,hgt]

theorem recovering_layer (hγ : RecoveringPath s γ) (n : ℕ) :
    layer (γ n) = (n:ℤ) + layer (γ 0) := by
  have h := hγ.length n
  simp only [layer, Prod.fst_sub, Prod.snd_sub] at h ⊢
  omega

theorem recovering_layer_atTop (hγ : RecoveringPath s γ) :
    Tendsto (layer ∘ γ) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b - layer (γ 0)).toNat] with n hn
  rw [Function.comp_apply, recovering_layer hγ]
  omega

private theorem scaled_bound (hγ : RecoveringPath s γ) (n : ℕ) :
    Shape.scaled n (γ n - γ 0) ∈ Set.Icc (0 : ℝ × ℝ) (1,1) := by
  have hn := hγ.nonneg n
  have hl := hγ.length n
  refine ⟨Shape.scaled_nonneg _ hn, ?_⟩
  rcases n.eq_zero_or_pos with rfl | hp
  · simp [Shape.scaled, Prod.le_def]
  simp only [Shape.scaled, Prod.le_def, div_le_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ) < n), one_mul]
  simp only [layer, Prod.le_def, Prod.fst_zero, Prod.snd_zero] at hn hl
  exact_mod_cast (show (γ n - γ 0).1 ≤ (n:ℤ) ∧ (γ n - γ 0).2 ≤ (n:ℤ) by omega)

theorem recovering_fraction_limit (hγ : RecoveringPath s γ) {m : ℕ → ℕ} (hm : StrictMono m)
    {z : ℝ × ℝ} (ht : Tendsto (fun j => Shape.scaled (m j) (γ (m j) - γ 0)) atTop (𝓝 z)) :
    Tendsto (fun j => stepFraction (γ (m j))) atTop (𝓝 z.1) := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm.tendsto_atTop
  have h₁ := (tendsto_const_nhds (x := ((γ 0).1:ℝ))).div_atTop hn
  have h₂ := (tendsto_const_nhds (x := (layer (γ 0):ℝ))).div_atTop hn
  have h := (ht.fst_nhds.add h₁).div ((tendsto_const_nhds (x := (1:ℝ))).add h₂)
    (by norm_num)
  rw [add_zero, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [hm.tendsto_atTop.eventually (eventually_ne_atTop 0)] with j hj
  have hne : (m j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  simp only [Pi.div_apply, Function.comp_apply, Shape.scaled, Prod.fst_sub, Int.cast_sub, stepFraction,
    recovering_layer hγ (m j), Int.cast_add, Int.cast_natCast]
  rw [← add_div, sub_add_cancel, ← div_self hne, ← add_div, div_div_div_cancel_right₀ hne]

theorem DirectedState.tendsto (hs : DirectedState μ p s) (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p) (hγ : RecoveringPath s γ) :
    Tendsto γ atTop (contactFilter μ p) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (recovering_layer_atTop hγ),
    tendsto_comap_iff.mpr ?_⟩
  by_contra h
  obtain ⟨S,hS,hout⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨k,hk,hk'⟩ := extraction_of_frequently_atTop hout
  obtain ⟨z, -, m, hm, ht⟩ := isCompact_Icc.tendsto_subseq (fun n => scaled_bound hγ (k n))
  have hdir : AccumulationDirection γ z := ⟨k ∘ m, hk.comp hm, ht⟩
  obtain ⟨-,ρ,hρ,he⟩ := hs.2 γ hγ z hdir
  have hsum := (hγ.direction_mem hdir).2
  have hfst : z.1 = z.2 * ρ := congrArg Prod.fst he
  have hfrac : z.1 = fraction ρ := by
    unfold fraction
    rw [eq_div_iff (add_pos_of_nonneg_of_pos hρ.1 zero_lt_one).ne']
    linarith only [hfst, congrArg (· * ρ) hsum]
  have hmem : z.1 ∈ simplexContacts μ (Shape.slope μ p) :=
    hfrac.symm ▸ (fraction_contact_iff hμ hp hρ.1).mpr hρ
  have hlim := (recovering_fraction_limit hγ (hk.comp hm) ht).mono_right (nhds_le_nhdsSet hmem)
  obtain ⟨j,hj⟩ := (hlim.eventually_mem hS).exists
  exact hk' (m j) hj

theorem DirectedState.ray_tendsto (hs : DirectedState μ p s) (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p) (x : Site) : Tendsto (ray s x) atTop (contactFilter μ p) :=
  hs.tendsto hμ hp (recovering_ray hs.1 x)

end LPP.Directional
