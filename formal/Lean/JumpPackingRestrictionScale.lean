import JumpAncestorScalePartition

noncomputable section
open Real
namespace KpzJumpAudit

/-- A trimmed outer interval occupies a fixed fraction of the slab.
Its width and amplitude are comparable from below using only the
linear/square-root time-ratio estimates, so a full-slab corridor
and lower score bound can be used at the restriction's own scale. -/
theorem packing_restriction_scale (T n l L₀ L : ℕ) (A : ℕ→ℝ) (W : ℕ→ℕ)
    (C₀ C D E α : ℝ) (hl : 0<l) (hn : 0<n) (hnT : n≤T)
    (hα : 0<α) (hfrac : α*T≤n)
    (hD : 0<D) (hE : 0<E) (hC₀ : 0≤C₀)
    (hA : ∀ t,0<A t) (hW : ∀ t,0<W t)
    (HR : ∀ h T : ℕ,0<h→h≤T→ (W T:ℝ)≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (hL : ((L₀:ℝ)+1)*D/α≤L) (hC : C₀*E*Real.sqrt (1/α)≤C) :
    (L₀*l:ℕ)*W T≤(L*l:ℕ)*W n ∧
    ((L₀*l:ℕ)+1)*W T≤((L*l:ℕ)+1)*W n ∧ C₀*l*A T≤C*l*A n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hTr : 0<(T:ℝ) := by exact_mod_cast hn.trans_le hnT
  have hratio : (T:ℝ)/n≤1/α := by
    apply (div_le_div_iff₀ hn' hα).2
    linarith
  have hWn : 0<(W n:ℝ) := by exact_mod_cast hW n
  obtain ⟨H₁,H₂⟩ := HR n T hn hnT
  have hW' : (W T:ℝ)≤D/α*W n := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hD.le) hWn.le
    calc
      _≤D*T/n*W n := H₁
      _=D*((T:ℝ)/n)*W n := by ring
      _≤D*(1/α)*W n := H
      _=_ := by ring
  have hA' : A T≤E*Real.sqrt (1/α)*A n :=
    H₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) hE.le) (hA n).le)
  have hl' : 1≤(l:ℝ) := by exact_mod_cast hl
  have hL' : (L₀:ℝ)*l+1≤((L₀:ℝ)+1)*l := by linarith
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hL' (by positivity : 0≤(W T:ℝ))) (show 0≤(1:ℝ) by norm_num)
  have H' : ((L₀:ℝ)+1)*l*W T≤(L:ℝ)*l*W n := by
    calc
      _≤((L₀:ℝ)+1)*l*(D/α*W n) := mul_le_mul_of_nonneg_left hW' (by positivity)
      _=((L₀:ℝ)+1)*D/α*l*W n := by ring
      _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity)) hWn.le
  have H'' : ((L₀:ℝ)*l+1)*W T≤(L:ℝ)*l*W n := (mul_le_mul_of_nonneg_right hL' (by positivity)).trans H'
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show (L₀:ℝ)*l*W T≤(L:ℝ)*l*W n from
      (mul_le_mul_of_nonneg_right (by linarith : (L₀:ℝ)*l≤(L₀:ℝ)*l+1) (by positivity)).trans H'')
  · exact_mod_cast (show ((L₀:ℝ)*l+1)*W T≤((L:ℝ)*l+1)*W n from H''.trans
      (mul_le_mul_of_nonneg_right (by linarith) hWn.le))
  · calc
      _≤C₀*l*(E*Real.sqrt (1/α)*A n) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _=C₀*E*Real.sqrt (1/α)*l*A n := by ring
      _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (hA n).le

#print axioms packing_restriction_scale
end KpzJumpAudit
