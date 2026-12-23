import JumpAncestorIntegerCountBasic
import JumpAncestorIntegerSurvivalShift
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Stationarity of adjacent ancestral changes under the actual
reanchored input and independent iid future law. -/
theorem iid_ancestor_change_shift (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) (b d : ℝ) (n : ℕ)
    (x : ℤ) :
    let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
    P.real {s | stateAncestor b d n s x≠stateAncestor b d n s (x+1)}=
      P.real {s | stateAncestor b d n s 0≠stateAncestor b d n s 1} := by
  dsimp only
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let A := stateAncestor b d n
  let F : Set AncState := {s | A s 0≠A s 1}
  have hF : MeasurableSet F :=
    (measurableSet_eq_fun (stateAncestor_measurable b d n 0) (stateAncestor_measurable b d n 1)).compl
  let f := Prod.map (inputShift x) (noiseShift x)
  have hf : MeasurePreserving f P P := (hρ x).prod (noiseShift_preserving μ x)
  have he : f ⁻¹' F={s | A s x≠A s (x+1)} := by
    ext s
    have H := stateAncestor_shift b d n s x 0
    have H' := stateAncestor_shift b d n s x 1
    rw [zero_add] at H
    rw [add_comm 1] at H'
    change (A (f s) 0≠A (f s) 1) ↔ A s x≠A s (x+1)
    change A (f s) 0+x=A s x at H
    change A (f s) 1+x=A s (x+1) at H'
    omega
  rw [←he]
  exact congrArg ENNReal.toReal (hf.measure_preimage hF.nullMeasurableSet)

def iidSurvivalRate (μ : Measure ℝ) (ρ : Measure AncInput) (b d : ℝ) (n : ℕ) : ℝ :=
  (ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))).real {s | ∃ x,stateAncestor b d n s x=0}

/-- Exact E D=1+wR for unrestricted two-sided actual iid LPP, with
R the probability an origin survives, not merely an adjacent event. -/
theorem iid_integer_ancestor_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) (b d : ℝ) (n w : ℕ) :
    let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
    (∫ s,(integerAncestorCount b d n 0 w s:ℝ) ∂P)=1+(w:ℝ)*iidSurvivalRate μ ρ b d n := by
  dsimp only
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let A := stateAncestor b d n
  let E (k : ℕ) := {s | A s k≠A s ((k:ℤ)+1)}
  let f (k : ℕ) := (E k).indicator (fun _ : AncState=>(1:ℝ))
  have hE (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_eq_fun (stateAncestor_measurable b d n k)
      (stateAncestor_measurable b d n ((k:ℤ)+1))).compl
  have hf (k : ℕ) : Integrable (f k) P := (integrable_const 1).indicator (hE k)
  have he : (fun s=>(integerAncestorCount b d n 0 w s:ℝ)) =
      (fun s=>(1:ℝ)+(∑ k∈Finset.range w,f k s)) := by
    funext s
    unfold integerAncestorCount
    simp only [zero_add]
    have hc := monotone_image_count_int (fun j : ℕ=>stateAncestor b d n s j)
      (fun x y h=>intAncestor_monotone s.1 (fun t y=>s.2 (t,y)) b d n (show (x:ℤ)≤y by exact_mod_cast h)) w
    rw [hc]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : s∈E k
    · have h' : A s (k:ℤ)≠A s ((k:ℤ)+1) := h
      simp [f,h,h',A]
    · have h' : ¬A s (k:ℤ)≠A s ((k:ℤ)+1) := h
      simp [f,h,h',A]
  rw [he,integral_add (integrable_const 1) (integrable_finsetSum _ (fun k _=>hf k)),
      integral_finsetSum _ (fun k _=>hf k)]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  congr 1
  calc
    _=∑ k∈Finset.range w,P.real (E k) := by
      apply Finset.sum_congr rfl
      intro k hk
      change (∫ s,(E k).indicator (fun _ : AncState=>(1:ℝ)) s ∂P)=_
      rw [integral_indicator_const _ (hE k),smul_eq_mul,mul_one]
    _=∑ _k∈Finset.range w,iidSurvivalRate μ ρ b d n := by
      apply Finset.sum_congr rfl
      intro k hk
      unfold iidSurvivalRate
      exact (iid_ancestor_change_shift μ ρ hρ b d n k).trans (iid_ancestor_survival_eq_change μ ρ hρ b d n).symm
    _=_ := by simp

#print axioms iid_ancestor_change_shift
#print axioms iid_integer_ancestor_expectation
end KpzJumpAudit.FiniteLPP
