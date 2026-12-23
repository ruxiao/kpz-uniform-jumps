import JumpUniformJumpMoment
import JumpTubeIndependentTail

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- A stretched-exponential bound gives every nonnegative real moment.
Only the count-valued random variable is assumed measurable. -/
theorem integrable_count_rpow_of_stretched {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (hX : Measurable X)
    {β c C : ℝ} (hβ : 0 < β) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : ∀ z : ℝ, 0 ≤ z →
      μ.real {ω | z ≤ (X ω : ℝ)} ≤ C * Real.exp (-c * z^β))
    (q : ℝ) (hq : 0 ≤ q) : Integrable (fun ω => (X ω : ℝ)^q) μ := by
  let A := Real.exp 1
  let b := q + 1
  let δ := A^β - 1
  have hb : 0 < b := by unfold b; positivity
  have hA : 1 < A := Real.one_lt_exp_iff.mpr zero_lt_one
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_rpow hA hβ)
  let D := ((C + b/δ)/c)^(β⁻¹)
  have hD : 0 < D := by unfold D; positivity
  have hAB : A^q < Real.exp b := by
    unfold A b
    rw [← Real.exp_mul, one_mul]
    exact Real.exp_lt_exp.mpr (by linarith)
  refine integrable_count_rpow_of_geometric_tail μ X hX q D A _ hq hD hA hAB ?_
  intro n
  have h₁ : 1 + (n:ℝ)*δ ≤ (A^β)^n := by
    have hh := one_add_mul_le_pow (show -2 ≤ δ by linarith) n
    rwa [show 1 + δ = A^β by unfold δ; ring] at hh
  have h₂ : c*D^β = C + b/δ := by
    rw [show D^β = (C + b/δ)/c from Real.rpow_inv_rpow (by positivity) hβ.ne',
      mul_div_cancel₀ _ hc.ne']
  have h₃ : C + n*b ≤ c * (D*A^n)^β := by
    rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_natCast_mul hA₀.le,
      mul_comm (n:ℝ) β, Real.rpow_mul_natCast hA₀.le, ← mul_assoc, h₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C + b/δ))
    have h₄ : b/δ * ((n:ℝ)*δ) = n*b := by field_simp
    rw [mul_add (C + b/δ) 1, mul_one, add_mul C (b/δ), h₄]
    linarith [show 0 ≤ C*((n:ℝ)*δ) by positivity, show 0 ≤ b/δ by positivity]
  refine (ht _ (by positivity)).trans ?_
  have h₄ : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_nat_mul b n, one_div, ← Real.exp_neg, Real.exp_le_exp]
  linarith only [h₃]

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily) {a b : ℝ}

/-- A discrete estimate on the original finite-slope comparisons, with
parameters uniform in the mesh and the site, suffices for the continuous
threshold estimate on the exact jump count and all its moments. -/
theorem JRight_stretched_of_grid (hab : a ≤ b) (p₀ m : ℕ)
    {D K c : ℝ} (hm : 0 < m) (hD : 0 < D) (hK : 0 ≤ K) (hc : 0 < c)
    (h : ∀ p : ℕ, p₀ ≤ p → ∀ (x : LPP.Site) (s : ℕ) (z : ℕ → Icc a b), Monotone z →
      (iid uniformWeights).real {ω | D*((p:ℝ)+1)^m ≤
        (((Finset.range s).filter fun j => F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card : ℝ)}
        ≤ K * Real.exp (-c*p)) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧ ∀ x : LPP.Site,
      (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
        {ω | t ≤ (jumpCount (F.JRight x ω) a b : ℝ)} ≤ C * Real.exp (-γ*t^β)) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable
        (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)^q) (iid uniformWeights) := by
  let C := (K+1)*Real.exp (c*((p₀:ℝ)+2))
  let γ := c/D^((m:ℝ)⁻¹)
  have hC : 0 < C := by unfold C; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have hβ : 0 < (m:ℝ)⁻¹ := by positivity
  refine ⟨C, γ, (m:ℝ)⁻¹, hC, hγ, hβ, fun x => ?_⟩
  have ht := tube_stretched_nat p₀ m hm hD hK hc (iid uniformWeights)
    (fun ω => (jumpCount (F.JRight x ω) a b : ℝ))
    (fun p hp => F.JRight_tail_of_grid hab _ _ (h p hp) x)
  exact ⟨ht, integrable_count_rpow_of_stretched _ _ (F.JRight_count_measurable x a b)
    hβ hγ hC.le ht⟩

#print axioms integrable_count_rpow_of_stretched
#print axioms JRight_stretched_of_grid
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
