import JumpTubeSeparation

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {a b : ℝ} (P : TubeScales a b)

def TubeScales.price : ℝ :=
  2*P.K^4 + P.K*(P.T₀+2)*(b-a)^2

theorem TubeScales.price_pos : 0 < P.price := by
  have hk := zero_lt_one.trans_le P.hK
  unfold price
  positivity

theorem tubeW_step {d : ℝ} {n : ℕ} (hn : 0 < n) : tubeW d (n+1) ≤ 4*tubeW d n := by
  let μ := LPP.uniformWeights
  let hμ : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have H := @timeScale_subadditive μ hμ uniform_unit_ae (intercept (simplex μ) d) d n n
  have h : tubeA d (n+n) ≤ tubeA d n + tubeA d n - 1 := H
  have hc := tubeA_mono d (show n+1 ≤ n+n by omega)
  have hu : tubeA d (n+1) ≤ 2*tubeA d n := by linarith
  exact (pow_le_pow_left₀ (tubeA_pos _ _).le hu 2).trans_eq (by unfold tubeW; ring)

/-- Stop when a prescribed slope separation first becomes resolvable
at the intrinsic width. Both bounds are uniform in the horizon m. -/
theorem TubeScales.cutoff {d g : ℝ} (hd : d ∈ Icc a b) (hg : 0 < g) (hg' : g ≤ b-a)
    {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hfit : P.price*q < g^2*tubeW d m) :
    ∃ h : ℕ, 0 < h ∧ h ≤ m ∧ q*(P.T₀+1) ≤ h ∧
      2*P.K^4*q < g^2*tubeW d h ∧ g^2*tubeW d h ≤ 4*P.price*q := by
  have hk := zero_lt_one.trans_le P.hK
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hB : 0 ≤ P.K*(P.T₀+2)*(b-a)^2 := by positivity
  have small (h : ℕ) (hh : 0 < h) (ht : h ≤ q*(P.T₀+1)) :
      g^2*tubeW d h ≤ P.price*q := by
    have h' : (h:ℝ) ≤ q*((P.T₀:ℝ)+1) := by exact_mod_cast ht
    have hw := P.cap d hd h hh
    have hu : (h:ℝ)+1 ≤ q*((P.T₀:ℝ)+2) := by linarith
    have hv := tubeW_pos d h
    calc
      _ ≤ (b-a)^2 * (P.K * (q*((P.T₀:ℝ)+2))) := by
        apply mul_le_mul (by gcongr) (hw.trans (by gcongr)) hv.le (by positivity)
      _ = P.K*(P.T₀+2)*(b-a)^2*q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  let E := fun n => 0 < n ∧ P.price*q < g^2*tubeW d n
  have hex : ∃ n, E n := ⟨m,hm,hfit⟩
  let h := Nat.find hex
  obtain ⟨hp,hp'⟩ : E h := Nat.find_spec hex
  have hgt : q*(P.T₀+1) < h := lt_of_not_ge fun hle => hp'.not_ge (small h hp hle)
  refine ⟨h,hp,Nat.find_min' hex ⟨hm,hfit⟩,hgt.le,?_,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
      (Nat.cast_nonneg q)) hp'
  · have h₁ : 0 < h-1 := by
      have : 0 < q*(P.T₀+1) := by positivity
      omega
    have h₂ : g^2*tubeW d (h-1) ≤ P.price*q :=
      le_of_not_gt fun h' => Nat.find_min hex (show h-1 < h by omega) ⟨h₁,h'⟩
    have h₃ := tubeW_step (d := d) h₁
    rw [Nat.sub_add_cancel hp] at h₃
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg g),h₂]

#print axioms TubeScales.cutoff
end KpzJumpAudit.FiniteLPP
