import JumpCellWalks

noncomputable section
open MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

def packedEvent {ι : Type*} (E : ℤ → Set (ι → ℝᵒᵈ)) (l : ℕ) (base : ℤ) : Set (ι → ℝᵒᵈ) :=
  ⋃ K : {K : List ℤ // K∈selectedLists l base}, multiBox (K.val.map E)

/-- Probability of any selected successful list of at least a quarter
of l completed pieces. The list and subset are fully adaptive, but
the finite enumeration costs only 2*10^l; BK costs 10^(-3l). -/
theorem packedEvent_probability {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝᵒᵈ) [∀ i,IsProbabilityMeasure (μ i)]
    (E : ℤ → Set (ι → ℝᵒᵈ)) (l : ℕ) (base : ℤ)
    (hE : ∀ z, IsLowerSet (E z)) (hm : ∀ z, MeasurableSet (E z))
    (hp : ∀ z,(Measure.infinitePi μ).real (E z)≤(1/10^12:ℝ)) :
    (Measure.infinitePi μ).real (packedEvent E l base)≤2*(1/100:ℝ)^l := by
  classical
  let M := Measure.infinitePi μ
  have hsingle (K : {K : List ℤ // K∈selectedLists l base}) :
      M.real (multiBox (K.val.map E))≤(1/1000:ℝ)^l := by
    have hl : l≤4*K.val.length := selectedLists_large K.property
    have hh := lowerEvents_multiBox_small μ (K.val.map E) (1/10^12:ℝ) (by norm_num)
      (fun A ha => by obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha;exact hE z)
      (fun A ha => by obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha;exact hm z)
      (fun A ha => by obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha;exact hp z)
    rw [List.length_map] at hh
    refine hh.trans ?_
    have he : (1/10^12:ℝ)=(1/1000:ℝ)^4 := by norm_num
    rw [he,← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  have hcount : (Fintype.card {K : List ℤ // K∈selectedLists l base}:ℝ)≤2*(10:ℝ)^l := by
    rw [Fintype.card_coe]
    exact_mod_cast selectedLists_card l base
  calc
    _ ≤ ∑ K : {K : List ℤ // K∈selectedLists l base}, M.real (multiBox (K.val.map E)) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _K : {K : List ℤ // K∈selectedLists l base}, (1/1000:ℝ)^l :=
      Finset.sum_le_sum fun K _ => hsingle K
    _ = (Fintype.card {K : List ℤ // K∈selectedLists l base}:ℝ)*(1/1000:ℝ)^l := by simp
    _ ≤ 2*(10:ℝ)^l*(1/1000:ℝ)^l := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow];norm_num

theorem packedEvent_mem {ι : Type*} (E : ℤ → Set (ι → ℝᵒᵈ)) (l : ℕ) (base : ℤ)
    (L K : List ℤ) (hL : L∈allWalks l base) (hK : K.Sublist L) (hk : l≤4*K.length)
    {x : ι → ℝᵒᵈ} (hx : x∈multiBox (K.map E)) : x∈packedEvent E l base := by
  exact mem_iUnion.mpr ⟨⟨K,selectedLists_mem hL hK hk⟩,hx⟩

#print axioms packedEvent_probability
#print axioms packedEvent_mem
end KpzJumpAudit.FiniteLPP
