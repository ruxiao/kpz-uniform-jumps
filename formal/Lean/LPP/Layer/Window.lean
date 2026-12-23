module

public import LPP.Layer.Basic
import Mathlib.Tactic.Linarith

/-! # Finite windows in a moving layer frame, pp. 89–90 -/

@[expose] public section
noncomputable section

namespace LPP.Layer

/-- Both ends of the time interval and the spatial strip are included. -/
def inWindow (v c W R : ℝ) (s T : ℤ) (a : Site) : Prop :=
  s ≤ layer a ∧ layer a ≤ s+T ∧ |x v c W a| ≤ R

/-- Enumerate exactly the integer stations lying in each section of the strip. -/
def window (v c W R : ℝ) (s T : ℤ) : Finset Site :=
  (Finset.Icc s (s+T)).biUnion fun t =>
    (Finset.Icc ⌈v*t+c-R*W⌉ ⌊v*t+c+R*W⌋).image fun i => site i t

variable {v c W R R' : ℝ} {s T : ℤ} {a z : Site}

theorem mem_window (hW : 0 < W) :
    a ∈ window v c W R s T ↔ inWindow v c W R s T a := by
  have he : |x v c W a| ≤ R ↔ a.1 ∈ Finset.Icc
      ⌈v*layer a+c-R*W⌉ ⌊v*layer a+c+R*W⌋ := by
    rw [x,abs_div,abs_of_pos hW,div_le_iff₀ hW,abs_le,Finset.mem_Icc,Int.ceil_le,Int.le_floor]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  rw [inWindow,he,window,Finset.mem_biUnion]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    rw [layer_site]
    exact ⟨(Finset.mem_Icc.mp ht).1,(Finset.mem_Icc.mp ht).2,hi⟩
  · rintro ⟨hs,ht,h⟩
    exact ⟨layer a,Finset.mem_Icc.mpr ⟨hs,ht⟩,Finset.mem_image.mpr ⟨a.1,h,site_layer a⟩⟩

theorem inWindow.mono (ha : inWindow v c W R s T a) (h : R ≤ R') :
    inWindow v c W R' s T a :=
  ⟨ha.1,ha.2.1,ha.2.2.trans h⟩

theorem inWindow.layer_sub (ha : inWindow v c W R s T a) (hz : inWindow v c W R s T z) :
    |layer z-layer a| ≤ T := by
  obtain ⟨_,_,_⟩ := ha
  obtain ⟨_,_,_⟩ := hz
  rw [abs_le]
  omega

theorem inWindow.time (ha : inWindow v c W R s T a) (hT : 0 < T) :
    |((layer a:ℝ)-s)/T| ≤ 1 := by
  have hl : (s:ℝ) ≤ layer a := Int.cast_le.mpr ha.1
  have hu : (layer a:ℝ) ≤ s+T := by exact_mod_cast ha.2.1
  have hT' : 0 < (T:ℝ) := Int.cast_pos.mpr hT
  rw [abs_div,abs_of_pos hT',abs_of_nonneg (sub_nonneg.mpr hl),div_le_one hT']
  linarith only [hu]

end LPP.Layer
