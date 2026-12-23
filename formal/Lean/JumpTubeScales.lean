import JumpTubeScaleRaw

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- One intrinsic width A² for the confinement, separation and mass
transport arguments. The integer band parameters have been eliminated. -/
structure TubeScales (a b : ℝ) where
  κ : ℝ
  K : ℝ
  c : ℝ
  δ : ℝ
  T₀ : ℕ
  hκ : 0 < κ
  hκ' : κ < 1/4
  hK : 1 ≤ K
  hc : 0 < c
  hδ : 0 < δ
  cap : ∀ d ∈ Icc a b, ∀ n : ℕ, 0 < n → tubeW d n ≤ K*((n:ℝ)+1)
  growth : ∀ d ∈ Icc a b, ∀ h n : ℕ, 0 < h → h ≤ n →
    tubeW d n ≤ K * ((n:ℝ)/h)^(1-κ) * tubeW d h
  near : ∀ d ∈ Icc a b, ∀ f ∈ Icc a b, ∀ n : ℕ, 0 < n → T₀ ≤ n →
    |uniformContact f - uniformContact d| ≤ c*tubeW d n/n →
      |f-d| ≤ K/tubeA d n ∧ tubeW f n ≤ K*tubeW d n
  inverse : ∀ d ∈ Icc a b, ∀ f ∈ Icc a b, ∀ n : ℕ, 0 < n → T₀ ≤ n →
    |f-d| ≤ δ/tubeA d n →
      |uniformContact f - uniformContact d| ≤ K*tubeW d n/n ∧ tubeW f n ≤ K*tubeW d n

theorem uniform_tube_scales (a b : ℝ) (hab : a ≤ b) : Nonempty (TubeScales a b) := by
  obtain ⟨r,_,C₂,C₃,h₂,h₃,HS,κ,cp,Cp,hκ,hκ',_,hcp',HP,T,c,k,B₁,B₂,C,
    hc,hk,_,hb,hC,H⟩ := tube_power_nearby_raw a b hab
  let K := 1+C₂+C₂*Cp*C₃+C+C₂*B₂*C₃+c*C₃
  have hK : 1 ≤ K := by unfold K; linarith [show 0 < C₂*Cp*C₃ by positivity,
    show 0 < C₂*B₂*C₃ by positivity, show 0 < c*C₃ by positivity]
  have hbig : C₂ ≤ K ∧ C₂*Cp*C₃ ≤ K ∧ C ≤ K ∧ C₂*B₂*C₃ ≤ K ∧ c*C₃ ≤ K := by
    unfold K
    have hg : 0 < C₂*Cp*C₃ := by positivity
    have ht : 0 < C₂*B₂*C₃ := by positivity
    have hh : 0 < c*C₃ := by positivity
    split_ands <;> linarith
  obtain ⟨hk₁,hk₂,hk₃,hk₄,hk₅⟩ := hbig
  have hwidth (d : ℝ) (hd : d ∈ Icc a b) (f : ℝ) (hf : f ∈ Icc a b)
      (n : ℕ) (hn : 0 < n) (hw : tubeRaw r f n ≤ B₂*tubeRaw r d n) :
      tubeW f n ≤ K*tubeW d n := by
    calc
      _ ≤ C₂ * (B₂*tubeRaw r d n) :=
        (HS f hf n hn).1.trans (mul_le_mul_of_nonneg_left hw h₂.le)
      _ ≤ C₂ * (B₂*(C₃*tubeW d n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (HS d hd n hn).2 hb.le) h₂.le
      _ = C₂*B₂*C₃*tubeW d n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk₄ (tubeW_pos _ _).le
  refine ⟨⟨κ,K,c/C₂,k,T,hκ,hκ',hK,by positivity,hk,?_,?_,?_,?_⟩⟩
  · intro d hd n hn
    exact (HS d hd n hn).1.trans
      (mul_le_mul hk₁ (tubeRaw_le r d n) (by unfold tubeRaw; positivity) (by linarith))
  · intro d hd h n hh hn
    have hn' : 0 < n := by omega
    let q := ((n:ℝ)/h)^(1-κ)
    have hq : 0 < q := by unfold q; positivity
    calc
      _ ≤ C₂*(Cp*q*tubeRaw r d h) := (HS d hd n (by omega)).1.trans
        (mul_le_mul_of_nonneg_left (HP d hd h n hh hn).2 h₂.le)
      _ ≤ C₂*(Cp*q*(C₃*tubeW d h)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (HS d hd h hh).2 (by positivity)) h₂.le
      _ = C₂*Cp*C₃*q*tubeW d h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk₂ hq.le) (tubeW_pos _ _).le
  · intro d hd f hf n hn hT hv
    have hu : |uniformContact f - uniformContact d| ≤ c*tubeRaw r d n/n := by
      refine hv.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      refine (mul_le_mul_of_nonneg_left (HS d hd n hn).1 (by positivity : 0 ≤ c/C₂)).trans_eq ?_
      field_simp
    have H' := (H d hd n hT).1 f hu
    exact ⟨H'.1.trans (div_le_div_of_nonneg_right hk₃ (tubeA_pos _ _).le),
      hwidth d hd f hf n hn H'.2.2⟩
  · intro d hd f hf n hn hT hu
    have hv := (H d hd n hT).2 f hu
    refine ⟨hv.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)),
      hwidth d hd f hf n hn ((H d hd n hT).1 f hv).2.2⟩
    exact (mul_le_mul_of_nonneg_left (HS d hd n hn).2 hc.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk₅ (tubeW_pos _ _).le)

#print axioms uniform_tube_scales
end KpzJumpAudit.FiniteLPP
