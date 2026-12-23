import JumpLabelMassTransport
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Classical MeasureTheory Set Finset
namespace KpzJumpAudit
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact finite-depth budget: surviving birth intensities give a
lower bound on the local increment mismatch, with error at most the
survival intensity of the depth-n unmarked ancestor labels. -/
theorem label_finite_separation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω→ℤ→ℕ×ℤ) (n : ℕ) (D : Set Ω) (hD : MeasurableSet D)
    (hm : ∀ x,Measurable (fun s=>L s x))
    (hb : ∀ᵐ s ∂μ,∀ x,(L s x).2≤x ∧ x≤(L s x).2+n)
    (hi : ∀ᵐ s ∂μ,∀ x y z : ℤ,x≤y→y≤z→L s x=L s z→L s x=L s y)
    (hl : ∀ᵐ s ∂μ,(L s 0).1≤n)
    (hstrict : ∀ᵐ s ∂μ,(labelStart (L s) 0 ∧ 0<(L s 0).1→s∈D) ∧
      (s∈D→labelStart (L s) 0))
    (hshift : ∀ j k : ℕ,j≤n→k≤n→
      μ.real {s | L s k=(j,0) ∧ labelStart (L s) k} =
      μ.real {s | L s 0=(j,-(k:ℤ)) ∧ labelStart (L s) 0}) :
    let Q := fun j=>μ.real {s | ∃ x,L s x=(j,0)}
    (∑ k∈Finset.range n,Q (k+1)) ≤ μ.real D ∧
      μ.real D≤(∑ k∈Finset.range n,Q (k+1))+Q 0 := by
  dsimp only
  let Q := fun j=>μ.real {s | ∃ x,L s x=(j,0)}
  let C := fun j : ℕ=>{s | (L s 0).1=j ∧ labelStart (L s) 0}
  have hC (j : ℕ) : MeasurableSet (C j) := by
    have H : Measurable (fun s=>(L s 0).1) := measurable_fst.comp (hm 0)
    exact (measurableSet_eq_fun H (measurable_const (a := j))).inter
      ((measurableSet_eq_fun (hm (0-1)) (hm 0)).compl)
  have hQ (j : ℕ) (hj : j≤n) : Q j=μ.real (C j) :=
    label_survival_intensity μ L n j hm hb hi (fun k hk=>hshift j k hj hk)
  let ind (S : Set Ω) := S.indicator (fun _ : Ω=>(1:ℝ))
  have iInt (S : Set Ω) (hS : MeasurableSet S) : Integrable (ind S) μ :=
    (integrable_const 1).indicator hS
  have iEq (S : Set Ω) (hS : MeasurableSet S) : (∫ s,ind S s ∂μ)=μ.real S := by
    change (∫ s,S.indicator (fun _ : Ω=>(1:ℝ)) s ∂μ)=_
    rw [integral_indicator_const _ hS,smul_eq_mul,mul_one]
  have hSum : (∫ s,∑ k∈Finset.range n,ind (C (k+1)) s ∂μ) =
      ∑ k∈Finset.range n,Q (k+1) := by
    rw [integral_finsetSum _ (fun k _=>iInt _ (hC _))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iEq _ (hC _),hQ _ (by have := Finset.mem_range.mp hk;omega)]
  have hsumEval (s : Ω) (H : (L s 0).1≤n) :
      (∑ k∈Finset.range n,ind (C (k+1)) s)=
        if labelStart (L s) 0 ∧ 0<(L s 0).1 then 1 else 0 := by
    by_cases h : labelStart (L s) 0 ∧ 0<(L s 0).1
    · let k := (L s 0).1-1
      have hk : k∈Finset.range n := Finset.mem_range.mpr (by omega)
      have hv : (L s 0).1=k+1 := by omega
      have hc : s∈C (k+1) := ⟨hv,h.1⟩
      rw [if_pos h,Finset.sum_eq_single k]
      · simp [ind,hc]
      · intro l hl hne
        have hn : s∉C (l+1) := by intro he;have hh := he.1;omega
        simp [ind,hn]
      · exact fun hn=>False.elim (hn hk)
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro k hk
      have hn : s∉C (k+1) := by intro he;exact h ⟨he.2,by have hh:=he.1;omega⟩
      simp [ind,hn]
  have lower : (fun s=>∑ k∈Finset.range n,ind (C (k+1)) s) ≤ᵐ[μ] ind D := by
    filter_upwards [hl,hstrict] with s H Hp
    rw [hsumEval s H]
    by_cases h : labelStart (L s) 0 ∧ 0<(L s 0).1
    · simp [h,ind,Hp.1 h]
    · by_cases hh : s∈D <;> simp [h,ind,hh]
  have upper : ind D ≤ᵐ[μ] fun s=>(∑ k∈Finset.range n,ind (C (k+1)) s)+ind (C 0) s := by
    filter_upwards [hl,hstrict] with s H Hp
    rw [hsumEval s H]
    by_cases h : s∈D
    · have hstart := Hp.2 h
      by_cases hpos : 0<(L s 0).1
      · have hn : s∉C 0 := by intro H';have := H'.1;omega
        simp [ind,h,hstart,hpos,hn]
      · have hc : s∈C 0 := ⟨by omega,hstart⟩
        simp [ind,h,hstart,hpos,hc]
    · by_cases h' : labelStart (L s) 0 ∧ 0<(L s 0).1 <;>
        by_cases h'' : s∈C 0 <;> simp [ind,h,h',h'']
  have hI : Integrable (fun s=>∑ k∈Finset.range n,ind (C (k+1)) s) μ :=
    integrable_finsetSum _ (fun k _=>iInt _ (hC _))
  constructor
  · have H := integral_mono_ae hI (iInt _ hD) lower
    rwa [hSum,iEq _ hD] at H
  · have H := integral_mono_ae (iInt _ hD) (hI.add (iInt _ (hC 0))) upper
    change (∫ s,ind D s ∂μ) ≤ ∫ s,(∑ k∈Finset.range n,ind (C (k+1)) s)+ind (C 0) s ∂μ at H
    rw [integral_add hI (iInt _ (hC 0)),hSum,iEq _ hD,iEq _ (hC 0),←hQ 0 (Nat.zero_le _)] at H
    exact H

#print axioms label_finite_separation
end KpzJumpAudit
