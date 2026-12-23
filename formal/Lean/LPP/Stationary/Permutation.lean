module

public import LPP.Stationary.Graph
public import LPP.Stationary.Output
public import LPP.Paths.Influence

/-!
# Product-law coupling for the local comparison, pp. 32–33

Row zero supplies an unused independent weight. An infinite permutation
inserts it into row m < 0. A transposition gives the second experiment for
the pointwise pair inequality. Both transformations leave the rows used
before and after row m unchanged.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.Stationary.Coupling

variable {m r : ℤ} {ω η : Environment}

def permute (e : Equiv.Perm Site) (ω : Environment) : Environment := ω ∘ e

theorem iid_permute (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : Equiv.Perm Site) :
    MeasurePreserving (permute e) (iid μ) (iid μ) := by
  have he : permute e = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Site => ℝ) e.symm) := by
    funext ω x
    obtain ⟨y,rfl⟩ := e.symm.surjective x
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact congrArg ω (e.apply_symm_apply y)
  refine ⟨by unfold permute; fun_prop, ?_⟩
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : Site => μ) e.symm

def forward (m r : ℤ) (x : Site) : Site :=
  if x.2 = m then
    if r < x.1 then (x.1-1,m) else if x.1 = r then (r,0) else x
  else if x.2 = 0 ∧ r ≤ x.1 then (x.1+1,0) else x

def backward (m r : ℤ) (x : Site) : Site :=
  if x.2 = 0 then
    if r < x.1 then (x.1-1,0) else if x.1 = r then (r,m) else x
  else if x.2 = m ∧ r ≤ x.1 then (x.1+1,m) else x

def insertPerm (hm : m < 0) (r : ℤ) : Equiv.Perm Site where
  toFun := forward m r
  invFun := backward m r
  left_inv := by
    rintro ⟨k,l⟩
    by_cases h : l = m
    · subst l
      rcases lt_trichotomy k r with hk | rfl | hk
      · simp [forward, backward, hm.ne, hk.not_gt, hk.ne, hk.not_ge]
      · simp [forward, backward]
      · simp [forward, backward, hm.ne, hk, show r ≤ k-1 by omega]
    by_cases hl : l = 0
    · subst l
      rcases lt_or_ge k r with hk | hk
      · simp [forward, backward, h, hk.not_gt, hk.ne, hk.not_ge]
      · simp [forward, backward, h, hk, show r < k+1 by omega]
    · simp [forward,backward,h,hl]
  right_inv := by
    rintro ⟨k,l⟩
    by_cases h : l = 0
    · subst l
      rcases lt_trichotomy k r with hk | rfl | hk
      · simp [forward, backward, hm.ne', hk.not_gt, hk.ne, hk.not_ge]
      · simp [forward, backward]
      · simp [forward, backward, hm.ne', hk, show r ≤ k-1 by omega]
    by_cases hl : l = m
    · subst l
      rcases lt_or_ge k r with hk | hk
      · simp [forward, backward, h, hk.not_gt, hk.ne, hk.not_ge]
      · simp [forward, backward, h, hk, show r < k+1 by omega]
    · simp [forward,backward,h,hl]

def swapPerm (m r : ℤ) : Equiv.Perm Site := Equiv.swap (r,0) (r-1,m)

theorem insert_row (hm : m < 0) (r : ℤ) (ω : Environment) :
    (fun k => permute (insertPerm hm r) ω (k,m)) =
      insertWeight (fun k => ω (k,m)) r (ω (r,0)) := by
  funext k
  simp only [permute, Function.comp_apply, insertPerm, Equiv.coe_fn_mk, forward,
    insertWeight, ite_true]
  split_ifs <;> rfl

theorem insert_fixed (hm : m < 0) (r : ℤ) (ω : Environment) (x : Site)
    (hx : x.2 < 0) (hx' : x.2 ≠ m) : permute (insertPerm hm r) ω x = ω x := by
  simp [permute, insertPerm, forward, hx.ne, hx']

theorem swap_fixed (m r : ℤ) (ω : Environment) (x : Site)
    (hx : x.2 < 0) (hx' : x.2 ≠ m ∨ x.1 ≠ r-1) :
    permute (swapPerm m r) ω x = ω x := by
  have h0 : x ≠ (r,0) := by rintro rfl; exact lt_irrefl _ hx
  have h1 : x ≠ (r-1,m) := by rintro rfl; simp at hx'
  simp only [permute, Function.comp_apply, swapPerm, Equiv.swap_apply_of_ne_of_ne h0 h1]

theorem swap_weights (m r : ℤ) (ω : Environment) :
    permute (swapPerm m r) ω (r,0) = ω (r-1,m) ∧
      permute (swapPerm m r) ω (r-1,m) = ω (r,0) := by
  simp [permute, swapPerm]

theorem output_congr {s : ℕ} {h g : ℤ → ℝ} {i : ℤ}
    (he : ∀ x : Site, -(s : ℤ) ≤ x.2 → x.2 ≤ -1 → ω x = η x)
    (hh : ∀ k ≥ i, h k = g k) : output ω h s i = output η g s i := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simpa using hh i le_rfl
  rw [output_pos ω h hs, output_pos η g hs]
  apply iSup_congr
  intro k
  have hp : passage ω (x := (i, -(s : ℤ))) (y := (k.1, -1)) ⟨k.2, by dsimp; omega⟩ =
      passage η (x := (i, -(s : ℤ))) (y := (k.1, -1)) ⟨k.2, by dsimp; omega⟩ :=
    le_antisymm (passage_mono_on _ fun v hl hu => (he v hl.2 hu.le.2).le)
      (passage_mono_on _ fun v hl hu => (he v hl.2 hu.le.2).ge)
  unfold originValue
  rw [hp, he _ (by dsimp; omega) le_rfl, hh k k.2]

variable {p q : ℝ}

/-- Only sites at or above the start and strictly below row zero enter
the finite-time profile. -/
theorem profile_congr (ho : Optimal p q ω) (ha : Optimal p q η)
    {x : Site} (he : ∀ v : Site, x ≤ v → v.2 < 0 → ω v = η v) :
    profile p q ω x = profile p q η x := by
  by_cases hx : x.2 < 0
  · have hp (y : Site) (hy : y.2 = -1) (h : x ≤ y) : payoff ω p h = payoff η p h := by
      have hh : passage ω h = passage η h :=
        le_antisymm (passage_mono_on h fun v hl hu => (he v hl
          (hu.le.2.trans_lt (by omega))).le)
          (passage_mono_on h fun v hl hu => (he v hl (hu.le.2.trans_lt (by omega))).ge)
      rw [payoff, payoff, hh, he y h (by omega)]
    obtain ⟨y,hy,hxy,h1⟩ := (ho x hx).2
    obtain ⟨z,hz,hxz,h2⟩ := (ha x hx).2
    exact le_antisymm ((h1.trans (hp y hy hxy)).trans_le ((ha x hx).1 y hy hxy))
      ((h2.trans (hp z hz hxz).symm).trans_le ((ho x hx).1 z hz hxz))
  · simp [profile, hx]

theorem previous_input (ho : Optimal p q ω) (ha : Optimal p q η)
    (he : ∀ v : Site, m < v.2 → v.2 < 0 → ω v = η v) :
    (fun k => profile p q ω (k,m+1)) = fun k => profile p q η (k,m+1) := by
  funext k
  exact profile_congr ho ha fun v hv h0 => he v (by have := hv.2; dsimp at this; omega) h0

end LPP.Stationary.Coupling
