import JumpLabelClassStart
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section
open Classical MeasureTheory Set Finset
namespace KpzJumpAudit
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite mass transport for an arbitrary almost-sure bounded interval
label partition, one level at a time. The translate hypothesis concerns
only the paired local start event, not independence. -/
theorem label_survival_intensity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω→ℤ→ℕ×ℤ) (n j : ℕ)
    (hm : ∀ x,Measurable (fun s=>L s x))
    (hb : ∀ᵐ s ∂μ,∀ x,(L s x).2≤x ∧ x≤(L s x).2+n)
    (hi : ∀ᵐ s ∂μ,∀ x y z : ℤ,x≤y→y≤z→L s x=L s z→L s x=L s y)
    (hshift : ∀ k : ℕ,k≤n→
      μ.real {s | L s k=(j,0) ∧ labelStart (L s) k} =
      μ.real {s | L s 0=(j,-(k:ℤ)) ∧ labelStart (L s) 0}) :
    μ.real {s | ∃ x,L s x=(j,0)} =
      μ.real {s | (L s 0).1=j ∧ labelStart (L s) 0} := by
  let E : ℕ→Set Ω := fun k=>{s | L s k=(j,0) ∧ labelStart (L s) k}
  let F : ℕ→Set Ω := fun k=>{s | L s 0=(j,-(k:ℤ)) ∧ labelStart (L s) 0}
  let A : Set Ω := {s | ∃ x,L s x=(j,0)}
  let C : Set Ω := {s | (L s 0).1=j ∧ labelStart (L s) 0}
  let r := Finset.range (n+1)
  have hA : MeasurableSet A := by
    have he : A=⋃ x : ℤ,{s | L s x=(j,0)} := by ext s;simp [A]
    rw [he]
    exact MeasurableSet.iUnion fun x=>measurableSet_eq_fun (hm x) measurable_const
  have hs (x : ℤ) : MeasurableSet {s | labelStart (L s) x} :=
    (measurableSet_eq_fun (hm (x-1)) (hm x)).compl
  have hC : MeasurableSet C :=
    (measurableSet_eq_fun (measurable_fst.comp (hm 0)) measurable_const).inter (hs 0)
  have hE (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_eq_fun (hm k) measurable_const).inter (hs k)
  have hF (k : ℕ) : MeasurableSet (F k) :=
    (measurableSet_eq_fun (hm 0) measurable_const).inter (hs 0)
  let ind (S : Set Ω) := S.indicator (fun _ : Ω=>(1:ℝ))
  have integ (S : Set Ω) (hS : MeasurableSet S) : Integrable (ind S) μ :=
    (integrable_const 1).indicator hS
  have hInt (S : Set Ω) (hS : MeasurableSet S) :
      ∫ s,ind S s ∂μ = μ.real S := by
    change ∫ s,S.indicator (fun _ : Ω=>(1:ℝ)) s ∂μ=_
    rw [integral_indicator_const _ hS,smul_eq_mul,mul_one]
  have hsumE : ind A =ᵐ[μ] fun s=>∑ k∈r,ind (E k) s := by
    filter_upwards [hb,hi] with s H I
    by_cases h : ∃ x,L s x=(j,0)
    · obtain ⟨x,hx,hu⟩ := (label_class_start (L s) n H I j 0).mp h
      have hx' := Finset.mem_Icc.mp hx.1
      have hcast : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hx'.1
      have hr : x.toNat∈r := Finset.mem_range.mpr (by omega)
      have hEm : s∈E x.toNat := by simpa [E,hcast] using hx.2
      have hAm : s∈A := h
      rw [show ind A s=1 by simp [ind,hAm],Finset.sum_eq_single x.toNat]
      · simp [ind,hEm]
      · intro k hk hne
        have hn : s∉E k := by
          intro hh
          have hh' : (k:ℤ)∈Finset.Icc 0 (0+(n:ℤ)) := Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk;omega)
          have he := hu k ⟨hh',hh⟩
          omega
        simp [ind,hn]
      · exact fun hn=>False.elim (hn hr)
    · have hn : s∉A := h
      rw [show ind A s=0 by simp [ind,hn]]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hEn : s∉E k := fun he=>h ⟨k,he.1⟩
      simp [ind,hEn]
  have hsumF : ind C =ᵐ[μ] fun s=>∑ k∈r,ind (F k) s := by
    filter_upwards [hb] with s H
    by_cases h : s∈C
    · let k := (-(L s 0).2).toNat
      have H0 := H 0
      have hc : (k:ℤ)=-(L s 0).2 := Int.toNat_of_nonneg (by omega)
      have hk : k∈r := Finset.mem_range.mpr (by omega)
      have hval : L s 0=(j,-(k:ℤ)) := Prod.ext h.1 (by simp;omega)
      have hmF : s∈F k := ⟨hval,h.2⟩
      rw [show ind C s=1 by simp [ind,h],Finset.sum_eq_single k]
      · simp [ind,hmF]
      · intro l hl hne
        have hn : s∉F l := by
          intro hh
          have H' := congrArg Prod.snd (hval.symm.trans hh.1)
          simp at H'
          omega
        simp [ind,hn]
      · exact fun hn=>False.elim (hn hk)
    · rw [show ind C s=0 by simp [ind,h]]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hn : s∉F k := by
        intro hh
        exact h ⟨congrArg Prod.fst hh.1,hh.2⟩
      simp [ind,hn]
  change μ.real A=μ.real C
  rw [←hInt A hA,←hInt C hC,integral_congr_ae hsumE,integral_congr_ae hsumF,
    integral_finsetSum _ (fun k _=>integ _ (hE k)),integral_finsetSum _ (fun k _=>integ _ (hF k))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hInt _ (hE k),hInt _ (hF k)]
  exact hshift k (by have := Finset.mem_range.mp hk;omega)

#print axioms label_survival_intensity
end KpzJumpAudit
