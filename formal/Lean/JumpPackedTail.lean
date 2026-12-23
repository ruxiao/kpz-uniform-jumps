import JumpPackedProbability

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def packedTail {ι : Type*} (E : ℤ → Set (ι → ℝᵒᵈ)) (L0 : ℕ) (base : ℤ) : Set (ι → ℝᵒᵈ) :=
  ⋃ k : ℕ, packedEvent E (L0+k) base

theorem packedTail_probability {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝᵒᵈ) [∀ i,IsProbabilityMeasure (μ i)]
    (E : ℤ → Set (ι → ℝᵒᵈ)) (L0 : ℕ) (base : ℤ)
    (hE : ∀ z, IsLowerSet (E z)) (hm : ∀ z, MeasurableSet (E z))
    (hp : ∀ z,(Measure.infinitePi μ).real (E z)≤(1/10^12:ℝ)) :
    (Measure.infinitePi μ).real (packedTail E L0 base)≤3*(1/100:ℝ)^L0 := by
  let M := Measure.infinitePi μ
  let α : ℝ := 1/100
  let f (k : ℕ) := 2*α^(L0+k)
  have hprob (k : ℕ) : M.real (packedEvent E (L0+k) base)≤f k :=
    packedEvent_probability μ E (L0+k) base hE hm hp
  have hnn (k : ℕ) : 0≤f k := by unfold f α;positivity
  have hs : HasSum f (2*α^L0*(1-α)⁻¹) := by
    have hg := (hasSum_geometric_of_lt_one (r := α) (by norm_num [α]) (by norm_num [α])).mul_left (2*α^L0)
    simpa only [f,pow_add,mul_assoc] using hg
  have hbound (k : ℕ) : M (packedEvent E (L0+k) base)≤ENNReal.ofReal (f k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top M (packedEvent E (L0+k) base))]
    exact ENNReal.ofReal_le_ofReal (hprob k)
  have htail : M (packedTail E L0 base)≤ENNReal.ofReal (2*α^L0*(1-α)⁻¹) := by
    unfold packedTail
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hbound).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs.summable,hs.tsum_eq]
  have hreal := ENNReal.toReal_mono (by simp : ENNReal.ofReal (2*α^L0*(1-α)⁻¹)≠⊤) htail
  rw [ENNReal.toReal_ofReal (by unfold α;positivity)] at hreal
  change M.real (packedTail E L0 base)≤3*α^L0
  exact hreal.trans (by unfold α;norm_num; linarith only [show 0≤(1/100:ℝ)^L0 by positivity])

theorem packedTail_mem {ι : Type*} (E : ℤ → Set (ι → ℝᵒᵈ)) (L0 l : ℕ) (base : ℤ)
    (hl : L0≤l) {x : ι → ℝᵒᵈ} (hx : x∈packedEvent E l base) : x∈packedTail E L0 base := by
  apply mem_iUnion.mpr
  exact ⟨l-L0,by rw [Nat.add_sub_of_le hl];exact hx⟩

#print axioms packedTail_probability
end KpzJumpAudit.FiniteLPP
