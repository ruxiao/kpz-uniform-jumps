module

public import LPP.Stationary.OriginsBound
import Mathlib.Tactic.Linarith

/-!
# Translation segments in the reversed coordinates, pp. 32 and 34

A one-column translation of the unadjusted boundary becomes
`k ↦ h (k - 1) + 1` after the unit correction. For an affine input it
adds `p + 1` at every column. The four-point inequality controls both
output coordinates throughout each segment, including the endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {ω : Environment} {p q : ℝ} {s t : ℕ} {i j l : ℤ} {x y : ℝ}
  {h : ℤ → ℝ} {v w v' w' : ℝ}

/-- During this segment the columns strictly larger than `l` have already
been translated. The varying height is in the adjusted coordinates. -/
def segment (h : ℤ → ℝ) (l : ℤ) (x : ℝ) (k : ℤ) : ℝ :=
  if k < l then h k else if k = l then x else h (k - 1) + 1

theorem segment_le (h : ℤ → ℝ) (l : ℤ) (hxy : x ≤ y) :
    segment h l x ≤ segment h l y := by
  intro k
  unfold segment
  split_ifs <;> first | exact le_rfl | exact hxy

/-- The terminal configuration at one column is the starting configuration
at the next column in the order of the translation. -/
theorem segment_join (h : ℤ → ℝ) (l : ℤ) :
    segment h l (h (l - 1) + 1) = segment h (l - 1) (h (l - 1)) := by
  funext k
  unfold segment
  split_ifs <;> first | rfl | subst k; rfl | omega

theorem segment_bounds (hh : ∀ k : ℤ, h k ≤ h (k - 1) + 1)
    (hx : h l ≤ x) (hx' : x ≤ h (l - 1) + 1) (k : ℤ) :
    h k ≤ segment h l x k ∧ segment h l x k ≤ h (k - 1) + 1 := by
  unfold segment
  split_ifs with hkl he
  · exact ⟨le_rfl, hh _⟩
  · subst k
    exact ⟨hx, hx'⟩
  · exact ⟨hh _, le_rfl⟩

theorem affine_segment_mono (hx : -p * l ≤ x) (hx' : x ≤ -p * ((l - 1 : ℤ) : ℝ) + 1) :
    Monotone (fun k ↦ segment (fun a ↦ -p * a) l x k - -p * k) := by
  intro a b hab
  simp only [segment, Int.cast_sub, Int.cast_one] at hx' ⊢
  split_ifs with h₁ h₂ h₃ h₄ <;> first | omega | (subst_vars; linarith only [hx, hx'])

/-- The initial comparison in the proof on p. 34. Every intermediate
unadjusted difference is bounded by the difference at the affine input. -/
theorem IsOutput.affine_segment (hv : IsOutput ω (fun a ↦ -p * a) s i v)
    (hw : IsOutput ω (fun a ↦ -p * a) s j w)
    (hv' : IsOutput ω (segment (fun a ↦ -p * a) l x) s i v')
    (hw' : IsOutput ω (segment (fun a ↦ -p * a) l x) s j w')
    (hij : i ≤ j) (hx : -p * l ≤ x) (hx' : x ≤ -p * ((l - 1 : ℤ) : ℝ) + 1) :
    v' - w' + (j - i : ℤ) ≤ v - w + (j - i : ℤ) :=
  add_le_add (hv.compare hw hv' hw' hij (affine_segment_mono hx hx')) le_rfl

theorem IsOutput.affine_translation (hv : IsOutput ω (fun a ↦ -p * a) s i v) :
    IsOutput ω (fun k ↦ -p * ((k - 1 : ℤ) : ℝ) + 1) s i (v + (p + 1)) := by
  refine (hv.add_const (p + 1)).congr fun k _ ↦ ?_
  rw [Int.cast_sub, Int.cast_one]
  ring

/-- A deterministic bound at fixed depth. Vertical propagation adds at most
one unit of weight per row to the initial gap. -/
theorem Optimal.adjacent (ho : Optimal p q ω) (hw : ∀ y, ω y ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 ≤ p) (k : ℤ) (t : ℕ) :
    0 ≤ profile p q ω (k - 1, -(t : ℤ)) - profile p q ω (k, -(t : ℤ)) ∧
      profile p q ω (k - 1, -(t : ℤ)) - profile p q ω (k, -(t : ℤ)) ≤ p + t := by
  induction t with
  | zero =>
    simp only [profile, Nat.cast_zero, neg_zero, lt_self_iff_false, dite_false,
      Int.cast_sub, Int.cast_one]
    constructor <;> linarith
  | succ t ih =>
    let a : Site := (k - 1, -((t + 1 : ℕ) : ℤ))
    let b : Site := (k, -((t + 1 : ℕ) : ℤ))
    have ha : a.2 < 0 := by simp [a]; omega
    have hb : b.2 < 0 := by simp [b]; omega
    have he : east a = b := by simp [east, a, b]
    have ha' : north a = (k - 1, -(t : ℤ)) := by ext <;> simp [a, north]
    have hb' : north b = (k, -(t : ℤ)) := by ext <;> simp [b, north]
    have h₁ := ho.child_le hb (z := north b) (Or.inr rfl)
    rw [hb'] at h₁
    change 0 ≤ profile p q ω a - profile p q ω b ∧
      profile p q ω a - profile p q ω b ≤ p + ((t + 1 : ℕ) : ℝ)
    rw [ho.recursion ha, he, ha', Nat.cast_succ]
    have h₂ := max_le (le_add_of_nonneg_right (add_nonneg hp (Nat.cast_nonneg t)))
      (show profile p q ω (k - 1, -(t : ℤ)) ≤ profile p q ω b + (p + t) by
        linarith only [ih.2, h₁, (hw b).1])
    exact ⟨sub_nonneg.mpr ((le_max_left _ _).trans (le_add_of_nonneg_left (hw a).1)),
      by linarith only [h₂, (hw a).2]⟩


/-- The two-unit enlargement on p. 32 still has a uniform finite cutoff
over the entire family of admissible inputs to the remaining rows. -/
theorem ae_translation_cutoff {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, ∀ (t s : ℕ) (i : ℤ),
      let g := fun k ↦ profile p (Shape.price μ p) ω (k, -(t : ℤ))
      ∃ R : ℤ, i ≤ R ∧ ∀ h : ℤ → ℝ,
        (∀ k ≥ i, g k ≤ h k ∧ h k ≤ g (k - 1) + 3) →
        ∃ v, IsOutput (translate (0, -(t : ℤ)) ω) h s i v ∧
          ∀ hs : 0 < s, ∀ k : ℤ, R < k → ∀ hik : i ≤ k,
            originValue (translate (0, -(t : ℤ)) ω) hs hik + h k < v := by
  have hm : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hμ.support]
    exact Measure.support_mem_ae
  have hpos : 0 ≤ p := (integral_nonneg_of_ae (hm.mono fun _ ht ↦ ht.1)).trans hp.le
  filter_upwards [ae_perturbed_output hμ hp, ae_optimal hμ hp, hμ.ae_weights] with ω ht ho hw
  intro t s i
  obtain ⟨R, hR, hcut⟩ := ht (-(t : ℤ)) (by omega) s i (p + t + 3)
  refine ⟨R, hR, fun h hh ↦ hcut h fun k hik ↦ ?_⟩
  have h₁ := hh k hik
  have h₂ := ho.adjacent hw hpos k t
  rw [abs_of_nonneg (sub_nonneg.mpr h₁.1)]
  linarith only [h₁.2, h₂.2]

/-- An unmodified maximizing origin before a segment still gives a lower
bound throughout the segment. The upper bound is the full translation. -/
theorem IsOutput.segment_range (hv : IsOutput ω h s i v)
    (hv' : IsOutput ω (segment h l x) s i v')
    (hw : IsOutput ω (fun k ↦ h (k - 1) + 1) s i w)
    (hh : ∀ k : ℤ, h k ≤ h (k - 1) + 1) (hx : h l ≤ x) (hx' : x ≤ h (l - 1) + 1) :
    v ≤ v' ∧ v' ≤ w :=
  ⟨hv.mono hv' fun k _ ↦ (segment_bounds hh hx hx' k).1,
    hv'.mono hw fun k _ ↦ (segment_bounds hh hx hx' k).2⟩

/-- Beyond the cutoff every terminal choice of the perturbed input has
the same value as the original input if they agree up to the cutoff. -/
theorem IsOutput.eq_of_cutoff (hv : IsOutput ω h s i v) {g : ℤ → ℝ}
    (hw : IsOutput ω g s i w) {R : ℤ} (hi : i ≤ R)
    (he : ∀ k ∈ Set.Icc i R, h k = g k)
    (hcut : ∀ hs : 0 < s, ∀ k : ℤ, R < k → ∀ hik : i ≤ k, originValue ω hs hik + h k < v)
    (gcut : ∀ hs : 0 < s, ∀ k : ℤ, R < k → ∀ hik : i ≤ k, originValue ω hs hik + g k < w) :
    v = w := by
  rcases s.eq_zero_or_pos with rfl | hs
  · rw [isOutput_zero.mp hv, isOutput_zero.mp hw]
    exact he _ ⟨le_rfl, hi⟩
  obtain ⟨k, hk, hvk⟩ := hv.attained hs
  obtain ⟨m, hm, hwm⟩ := hw.attained hs
  have hk' : k ≤ R := le_of_not_gt fun h ↦ hvk.symm.not_lt (hcut hs k h hk)
  have hm' : m ≤ R := le_of_not_gt fun h ↦ hwm.symm.not_lt (gcut hs m h hm)
  apply le_antisymm
  · rw [hvk, he _ ⟨hk, hk'⟩]
    exact hw.le hs hk
  · rw [hwm, ← he _ ⟨hm, hm'⟩]
    exact hv.le hs hm

end LPP.Stationary

