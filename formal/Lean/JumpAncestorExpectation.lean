import JumpAncestorOrder
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact E D=1+wR identity for measurable monotone ancestry in a
stationary spatial window. The count is the image of actual terminals,
not a number of potentially different optimizing paths. -/
theorem ancestor_expected_count (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω→ℕ→ℕ) (ha : ∀ s,Monotone (a s)) (hm : ∀ x,Measurable (fun s=>a s x))
    (j w : ℕ) (R : ℝ) (hR : ∀ k<w,μ.real {s | a s (j+k)≠a s (j+k+1)}=R) :
    (∫ s, (((Finset.range (w+1)).image (fun k=>a s (j+k))).card:ℝ) ∂μ)=1+(w:ℝ)*R := by
  let E (k : ℕ) := {s | a s (j+k)≠a s (j+k+1)}
  let f (k : ℕ) := (E k).indicator (fun _ : Ω=>(1:ℝ))
  have hE (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_eq_fun (hm (j+k)) (hm (j+k+1))).compl
  have hf (k : ℕ) : Integrable (f k) μ := (integrable_const 1).indicator (hE k)
  have he : (fun s=>(((Finset.range (w+1)).image (fun k=>a s (j+k))).card:ℝ)) =
      (fun s=>(1:ℝ)+(∑ k∈Finset.range w,f k s)) := by
    funext s
    rw [monotone_image_count _ (ha s)]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : s∈E k
    · have h' : a s (j+k)≠a s (j+k+1) := h
      simp [f,h,h']
    · have h' : ¬a s (j+k)≠a s (j+k+1) := h
      simp [f,h,h']
  rw [he,integral_add (integrable_const 1) (integrable_finsetSum _ (fun k _=>hf k)),
      integral_finsetSum _ (fun k _=>hf k)]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  congr 1
  calc
    _=∑ k∈Finset.range w,μ.real (E k) := by
      apply Finset.sum_congr rfl
      intro k hk
      change (∫ s, (E k).indicator (fun _ : Ω=>(1:ℝ)) s ∂μ)=_
      rw [integral_indicator_const _ (hE k),smul_eq_mul,mul_one]
    _=∑ _k∈Finset.range w,R := Finset.sum_congr rfl fun k hk=>hR k (Finset.mem_range.mp hk)
    _=_ := by simp

#print axioms ancestor_expected_count
end KpzJumpAudit
