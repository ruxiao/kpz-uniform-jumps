import JumpFirstStop

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def highEndpoint {n : ℕ} (y : Fin (n+1)) (b d u : ℝ) : Set (Site n → ℝᵒᵈ) :=
  {x | -u ≤ endpointScore y x b d}

def highPrefix {n : ℕ} (y : Fin (n+1)) (b d H : ℝ) : Set (Site n → ℝᵒᵈ) :=
  {x | ∃ p : Path n y, ∃ i ≤ n, H < prefixScore x b d p i}

def highSuffix {n : ℕ} (y : Fin (n+1)) (b d H : ℝ) : Set (Site n → ℝᵒᵈ) :=
  {x | ∃ p : Path n y, ∃ i ≤ n, H < prefixScore x b d p n - prefixScore x b d p i}

/-- The lower tail is exponential in the number of bands, if the
good endpoint has probability r and the first-high prefix and suffix
events each have probability at most r/4. -/
theorem endpoint_exponential_BK {n : ℕ} (y : Fin (n+1))
    (μ : Site n → Measure ℝᵒᵈ) [∀ i, IsProbabilityMeasure (μ i)]
    (b d s u H r : ℝ) (hs : 0 < s) (hs' : |b| + |d| ≤ s)
    (hsmall : u + 2*H < s) (k : ℕ)
    (hμ : ∀ v, ∀ᵐ w ∂μ v, 0 ≤ OrderDual.ofDual w)
    (hgood : r ≤ (Measure.infinitePi μ).real (highEndpoint y b d u))
    (hpre : (Measure.infinitePi μ).real (highPrefix y b d H) ≤ r/4)
    (hsuf : (Measure.infinitePi μ).real (highSuffix y b d H) ≤ r/4) :
    (Measure.infinitePi μ).real
      {x | endpointScore y x b d ≤ -(2*(k:ℝ))*s} ≤ (1-r/2)^k := by
  let M := Measure.infinitePi μ
  let E := badSegments (segmentFamily (n := n) (y := y)) (segmentOffset b d s)
  have hmE : MeasurableSet E := badSegments_measurable _ _
  have hsub : highEndpoint y b d u ⊆ Eᶜ ∪ (highPrefix y b d H ∪ highSuffix y b d H) := by
    intro x hx
    by_cases h₁ : x ∈ highPrefix y b d H
    · exact Or.inr (Or.inl h₁)
    by_cases h₂ : x ∈ highSuffix y b d H
    · exact Or.inr (Or.inr h₂)
    have hp : ∀ p : Path n y, ∀ i ≤ n, prefixScore x b d p i ≤ H := by
      intro p i hi
      exact le_of_not_gt fun hh => h₁ ⟨p,i,hi,hh⟩
    have hq : ∀ p : Path n y, ∀ i ≤ n, prefixScore x b d p n - prefixScore x b d p i ≤ H := by
      intro p i hi
      exact le_of_not_gt fun hh => h₂ ⟨p,i,hi,hh⟩
    exact Or.inl (good_path_from_prefix_suffix x b d s u H hs hsmall hx hp hq)
  have he := (measureReal_mono (μ := M) hsub).trans (measureReal_union_le ..)
  have he' := measureReal_union_le (μ := M) (highPrefix y b d H) (highSuffix y b d H)
  have hcompl : M.real Eᶜ = 1 - M.real E := by
    rw [measureReal_compl hmE,probReal_univ]
  rw [hcompl] at he
  have hE : M.real E ≤ 1-r/2 := by
    change r ≤ M.real (highEndpoint y b d u) at hgood
    change M.real (highPrefix y b d H) ≤ r/4 at hpre
    change M.real (highSuffix y b d H) ≤ r/4 at hsuf
    linarith only [he,he',hpre,hsuf,hgood]
  exact (endpoint_bad_segment_BK y μ b d s hs hs' k hμ).trans
    (pow_le_pow_left₀ measureReal_nonneg hE k)

#print axioms endpoint_exponential_BK
end KpzJumpAudit.FiniteLPP
