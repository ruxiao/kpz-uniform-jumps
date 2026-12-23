import JumpFreeMean

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def endpointNegMean (n : ℕ) (y : Fin (n+1)) (μ : Measure ℝᵒᵈ) (b d : ℝ) : ℝ :=
  ∫ x, max 0 (-endpointScore y x b d) ∂Measure.infinitePi (fun _ : Site n => μ)

def preferredNegMean (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (n+1))).inf' ⟨0,Finset.mem_univ _⟩
    (fun y => endpointNegMean n y μ b d)

theorem preferredNegMean_attained (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) :
    ∃ y : Fin (n+1), preferredNegMean n μ b d = endpointNegMean n y μ b d := by
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_eq_inf'
    (⟨0,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (n+1))).Nonempty)
    (fun y => endpointNegMean n y μ b d)
  exact ⟨y,hy⟩

theorem preferredNegMean_nonneg (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) :
    0 ≤ preferredNegMean n μ b d := by
  obtain ⟨y,hy⟩ := preferredNegMean_attained n μ b d
  rw [hy]
  exact integral_nonneg fun _ => le_max_left _ _

/-- Exactly the running maximum of preferred endpoint negative moments
in §11.2 (with the deterministic 1 added). -/
def timeScale (N : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) : ℝ :=
  1 + (Finset.univ : Finset (Fin (N+1))).sup' ⟨0,Finset.mem_univ _⟩
    (fun h => preferredNegMean h.val μ b d)

theorem timeScale_ge_one (N : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) :
    1 ≤ timeScale N μ b d := by
  have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin (N+1))))
    (fun h => preferredNegMean h.val μ b d) (Finset.mem_univ (0 : Fin (N+1)))
  change 1 ≤ 1+_
  have h0 := (preferredNegMean_nonneg (0:ℕ) μ b d).trans h
  linarith only [h0]

theorem timeScale_preferred (N : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) (h : ℕ) (hh : h ≤ N) :
    ∃ y : Fin (h+1), endpointNegMean h y μ b d ≤ timeScale N μ b d := by
  obtain ⟨y,hy⟩ := preferredNegMean_attained h μ b d
  refine ⟨y,?_⟩
  rw [← hy]
  let j : Fin (N+1) := ⟨h,Nat.lt_succ_of_le hh⟩
  have hs := Finset.le_sup' (s := (Finset.univ : Finset (Fin (N+1))))
    (fun h => preferredNegMean h.val μ b d) (Finset.mem_univ j)
  change preferredNegMean h μ b d ≤ _
  unfold timeScale
  exact (show preferredNegMean h μ b d ≤ _ from hs).trans (by linarith)

/-- An exact comparison of the explicit parameter from the rigorous
stopping argument with the scale used in the draft. -/
theorem tail_scale_comparison (A u r B z : ℝ) (hA : 1 ≤ A) (hu : 0 ≤ u)
    (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B) (hz : 0 ≤ z) :
    Real.exp (1/2 - r*z/(4*(u+2*(1+2*A+8*A/r)+B+1))) ≤
      Real.exp (1/2 - z/(4*(23+B)*(u/r+A/r^2))) := by
  let s := u+2*(1+2*A+8*A/r)+B+1
  have hA' : 0 < A := by linarith
  have hs : 0 < s := by unfold s; positivity
  have hAr : 1 ≤ A/r := (le_div_iff₀ hr).mpr (by linarith)
  have hAr2 : A ≤ A/r := (le_div_iff₀ hr).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hr1 hA'.le])
  have hB' : B ≤ B*(A/r) := by nlinarith only [mul_le_mul_of_nonneg_left hAr hB]
  have h23 : s ≤ u+(23+B)*(A/r) := by
    have he : s = u+3+4*A+16*(A/r)+B := by unfold s; ring
    rw [he]
    nlinarith only [hAr,hAr2,hB']
  have hbound : s/r ≤ (23+B)*(u/r+A/r^2) := by
    apply (div_le_iff₀ hr).mpr
    have he : (23+B)*(u/r+A/r^2)*r = (23+B)*(u+A/r) := by field_simp <;> ring
    rw [he]
    nlinarith only [h23,hu,mul_nonneg (show 0≤22+B by linarith) hu]
  have hden : 0 < 4*(23+B)*(u/r+A/r^2) := by positivity
  have hden' : 0 < 4*(s/r) := by positivity
  have he : r*z/(4*s) = z/(4*(s/r)) := by field_simp <;> ring
  rw [Real.exp_le_exp]
  change (1/2 - r*z/(4*s)) ≤ _
  rw [he]
  have hz' := div_le_div_of_nonneg_left hz hden' (by linarith : 4*(s/r) ≤ 4*(23+B)*(u/r+A/r^2))
  linarith only [hz']

#print axioms timeScale_preferred
#print axioms tail_scale_comparison
end KpzJumpAudit.FiniteLPP
