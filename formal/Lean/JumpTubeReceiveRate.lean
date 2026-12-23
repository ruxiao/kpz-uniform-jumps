import JumpTubeReceiveProxy
import JumpTubeScaleRaw

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- The local birth bound at time q, applied to births of age at least
m, where 2q ≤ m ≤ 3q. -/
theorem tubeReceiveProxy_local {r : ℕ} {ε K : ℝ} (hloc : LocalBirthBound f r ε K)
    (q m : ℕ) (hq : 0 < q) (hq₁ : 2*q ≤ m) (hq₂ : m ≤ 3*q)
    (d : Icc a b) {J : Type} [Fintype J] (lo hi : J → Icc a b)
    (hord : ∀ j, lo j ≤ hi j) (hdis : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (hnear : ∀ j, |(lo j:ℝ) - d| ≤ ε * birthScale q d / birthWidth r q d ∧
      |(hi j:ℝ) - d| ≤ ε * birthScale q d / birthWidth r q d)
    (h : ℕ) (L U : ℤ) :
    (LPP.iid LPP.uniformWeights).real (tubeReceiveProxy f lo hi m h L U) * birthWidth r q d ≤
      9 * K * (Finset.Icc L U).card := by
  let p := ∑ j, (LPP.iid LPP.uniformWeights).real
    (actualBirthSurvival (f (lo j)).B (f (hi j)).B m)
  let c := ((Finset.Icc L U).card:ℝ)
  let W := (birthWidth r q d:ℝ)
  have hmc : (m:ℝ) ≤ 3*q := by exact_mod_cast hq₂
  have hp : 0 ≤ p := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hW : 0 ≤ W := Nat.cast_nonneg _
  have hK : (q:ℝ)*W*p ≤ K := hloc q m hq hq₁ d lo hi hord hdis hnear
  calc
    _ ≤ c*(3*m)*p*W := mul_le_mul_of_nonneg_right
      (tubeReceiveProxy_rate f lo hi hord m h L U) hW
    _ ≤ c*(3*(3*(q:ℝ)))*p*W := by gcongr
    _ = 9*((q:ℝ)*W*p)*c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num)) hc

private theorem tube_half_scale (d : ℝ) (m : ℕ) :
    birthScale (m/2) d ≤ 2*tubeA d m := by
  let μ := LPP.uniformWeights
  let hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hu : tubeA d (m+m) ≤ tubeA d m + tubeA d m :=
    (@timeScale_subadditive μ hd uniform_unit_ae (intercept (simplex μ) d) d m m).trans
      (sub_le_self _ zero_le_one)
  rw [two_mul]
  exact (tubeA_mono d (show 3*(m/2) ≤ m+m by omega)).trans hu

/-- A single radius and a single constant for the proxy bound in the
intrinsic scales. No independence assumption on the original and
replacement arrays enters this marginal estimate. -/
theorem uniform_tubeReceiveProxy (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ m : ℕ, 2 ≤ m → ∀ h : ℕ, ∀ d : Icc a b,
    ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) → (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    (∀ j, |(lo j:ℝ) - d| ≤ δ / tubeA d m ∧ |(hi j:ℝ) - d| ≤ δ / tubeA d m) →
    ∀ L U : ℤ,
    (LPP.iid LPP.uniformWeights).real (tubeReceiveProxy f lo hi m h L U) ≤
      K * (Finset.Icc L U).card / tubeW d m := by
  obtain ⟨r, ε, K, C₁, C₂, C₃, _, hε, hK, _, h₂, h₃, hs, hloc⟩ :=
    uniform_local_birth_bound a b Bm hab hBm f
  refine ⟨C₂*(9*K+1), ε/(2*C₃), by positivity, by positivity, ?_⟩
  intro m hm h d J _ lo hi hord hdis hnear L U
  let q := m/2
  let W := (birthWidth r q d : ℝ)
  let A := birthScale q d
  let B := tubeA d m
  have hq : 0 < q := by unfold q; omega
  have hq₁ : 2*q ≤ m := by unfold q; omega
  have hq₂ : m ≤ 3*q := by unfold q; omega
  have hW : 0 < W := by unfold W; exact_mod_cast hs.width_pos q hq d
  have hA : 0 < A := zero_lt_one.trans_le (birthScale_ge_one q d)
  have hB : 0 < B := tubeA_pos _ _
  have hu : W ≤ C₃*A^2 := (hs q hq d).2.2
  have hAB : A ≤ 2*B := tube_half_scale _ _
  have hr : ε/(2*C₃)/B ≤ ε*A/W := by
    rw [div_div, div_le_div_iff₀ (by positivity) hW]
    calc
      ε*W ≤ ε*(C₃*A^2) := by gcongr
      _ = ε*C₃*A*A := by ring
      _ ≤ ε*C₃*A*(2*B) := by gcongr
      _ = _ := by ring
  have hloc' := tubeReceiveProxy_local f hloc q m hq hq₁ hq₂ d lo hi hord hdis
    (fun j => ⟨(hnear j).1.trans hr, (hnear j).2.trans hr⟩) h L U
  have hw : tubeW d m ≤ C₂*W := (tubeW_mono d hq₂).trans (hs q hq d).2.1
  let p := (LPP.iid LPP.uniformWeights).real (tubeReceiveProxy f lo hi m h L U)
  have hp : 0 ≤ p := measureReal_nonneg
  apply (le_div_iff₀ (tubeW_pos _ _)).mpr
  calc
    p * tubeW d m ≤ p * (C₂*W) := mul_le_mul_of_nonneg_left hw hp
    _ = C₂*(p*W) := by ring
    _ ≤ C₂*(9*K*(Finset.Icc L U).card) := mul_le_mul_of_nonneg_left hloc' h₂.le
    _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith

#print axioms tubeReceiveProxy_local
#print axioms uniform_tubeReceiveProxy
end KpzJumpAudit.FiniteLPP
