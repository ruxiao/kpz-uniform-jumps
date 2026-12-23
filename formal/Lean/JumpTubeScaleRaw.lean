import JumpUniformPowerNearby
import JumpEventScale

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def tubeA (d : ℝ) (n : ℕ) : ℝ :=
  timeScale n (LPP.uniformWeights:Measure ℝᵒᵈ) (intercept (simplex LPP.uniformWeights) d) d

def tubeW (d : ℝ) (n : ℕ) : ℝ := (tubeA d n)^2

def tubeRaw (r : ℕ) (d : ℝ) (n : ℕ) : ℝ :=
  timeWidth n (LPP.uniformWeights:Measure ℝᵒᵈ)
    (intercept (simplex LPP.uniformWeights) d) d ((r:ℝ)^4)

theorem tubeA_one (d : ℝ) (n : ℕ) : 1 ≤ tubeA d n := timeScale_ge_one _ _ _ _
theorem tubeA_pos (d : ℝ) (n : ℕ) : 0 < tubeA d n := zero_lt_one.trans_le (tubeA_one d n)
theorem tubeW_one (d : ℝ) (n : ℕ) : 1 ≤ tubeW d n := one_le_pow₀ (tubeA_one d n)
theorem tubeW_pos (d : ℝ) (n : ℕ) : 0 < tubeW d n := zero_lt_one.trans_le (tubeW_one d n)
theorem tubeA_mono (d : ℝ) : Monotone (tubeA d) := timeScale_mono _ _ _
theorem tubeW_mono (d : ℝ) : Monotone (tubeW d) :=
  fun i _ h => pow_le_pow_left₀ (tubeA_pos d i).le (tubeA_mono d h) 2

theorem tubeRaw_le (r : ℕ) (d : ℝ) (n : ℕ) : tubeRaw r d n ≤ (n:ℝ)+1 := by
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
  unfold tubeRaw timeWidth timeBand
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem tube_power_nearby_raw (a e : ℝ) (hae : a≤e) :
    ∃ r : ℕ,10≤r ∧ ∃ C₂ C₃ : ℝ, 0<C₂ ∧ 0<C₃ ∧
      (∀ d∈Icc a e,∀ T : ℕ,0<T → tubeW d T ≤ C₂*tubeRaw r d T ∧ tubeRaw r d T ≤ C₃*tubeW d T) ∧
      ∃ κ cp Cp : ℝ,0<κ ∧ κ<1/4 ∧ 0<cp ∧ 0<Cp ∧
      (∀ d∈Icc a e,∀ h T : ℕ,0<h→h≤T→
        let μ := LPP.uniformWeights
        let b := intercept (simplex μ) d
        let W := fun n=>(timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
        cp*((T:ℝ)/h)^κ*W h≤W T ∧ W T≤Cp*((T:ℝ)/h)^(1-κ)*W h) ∧
      ∃ T₀ : ℕ,∃ c k B₁ B₂ C : ℝ,
      0<c ∧ 0<k ∧ 0<B₁ ∧ 0<B₂ ∧ 0<C ∧
      ∀ d∈Icc a e,∀ T : ℕ,T₀≤T→
        let μ := LPP.uniformWeights
        let A := timeScale T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d
        let W := fun d=>(timeWidth T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d ((r:ℝ)^4):ℝ)
        (∀ f : ℝ,|uniformContact f-uniformContact d|≤c*W d/T→
          |f-d|≤C/A ∧ B₁*W d≤W f ∧ W f≤B₂*W d) ∧
        (∀ f : ℝ,|f-d|≤k/A→|uniformContact f-uniformContact d|≤c*W d/T) := by
  let μ := LPP.uniformWeights
  obtain ⟨a',e',ε,ha',he',hε,Hnear⟩ := compact_near_contact_slopes μ LPP.uniform_conditionB a e hae
  have ha'e' := ha'.trans (hae.trans he')
  obtain ⟨r,hr,hs,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,Hscale,Hloss⟩ :=
    uniform_all_scales_loss_strip_compact a' e' ha'e'
  obtain ⟨κ,cp,Cp,hκ,hκ',hcp,hCp,Hpow⟩ :=
    uniform_width_power_both_on_scales a' e' ha'e' r hr hs C₁ C₂ C₃ L U hC₁ hC₂ hC₃ hL hU Hscale Hloss
  obtain ⟨T₁,c₀,B₁,B₂,C,hc₀,hB₁,hB₂,hC,Hwidth⟩ :=
    uniform_neighbor_width_on_scales a e a' e' ε hae ha' he' hε Hnear r C₂ C₃ L U hC₂ hC₃ hL hU
      (fun d hd T hT=>(Hscale d hd T hT).2)
  have Hscale' := fun d (hd:d∈Icc a e) T hT=>Hscale d (show d∈Icc a' e' from ⟨ha'.trans hd.1,hd.2.trans he'⟩) T hT
  obtain ⟨T₂,c,K,C',hc,hcc,hK,hC',Hend⟩ :=
    uniform_neighbor_endpoint_on_scales a e hae r C₁ C₂ C₃ L U c₀ hC₁ hC₂ hC₃ hL hU hc₀ Hscale'
  refine ⟨r,hr,C₂,C₃,hC₂,hC₃,(fun d hd T hT => ⟨(Hscale' d hd T hT).2.1,(Hscale' d hd T hT).2.2.1⟩),κ,cp,Cp,hκ,hκ',hcp,hCp,(fun d hd=>Hpow d ⟨ha'.trans hd.1,hd.2.trans he'⟩),max T₁ (max T₂ 1),c,K/2,B₁,B₂,C,hc,by positivity,hB₁,hB₂,hC,?_⟩
  intro d hd T hT
  dsimp only
  let A := timeScale T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d
  let W := fun d=>(timeWidth T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d ((r:ℝ)^4):ℝ)
  let v := uniformContact d
  have hTpos : 0<T := by omega
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hA : 0<A := zero_lt_one.trans_le (timeScale_ge_one T _ _ _)
  have hS := Hscale' d hd T hTpos
  have hW : 0<W d := pos_of_mul_pos_right ((sq_pos_of_pos hA).trans_le hS.2.1) hC₂.le
  let R := c*W d/T
  have hR : 0<R := by unfold R;positivity
  constructor
  · intro f hf
    apply Hwidth d hd f T ((le_max_left _ _).trans hT)
    exact hf.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hW.le) hTr.le)
  · intro f hf
    have hT₂ : T₂≤T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    have hl := Hend d hd T hT₂ (v-R) (by
      change |v-R-v|=R
      rw [show v-R-v= -R by ring,abs_neg,abs_of_pos hR])
    have hh := Hend d hd T hT₂ (v+R) (by
      change |v+R-v|=R
      rw [show v+R-v=R by ring,abs_of_pos hR])
    apply uniform_slope_radius_inverse d f R (K/A) hR (div_pos hK hA) hl.1 hh.1 hl.2.1 hh.2.1
    convert hf using 1; ring

#print axioms tube_power_nearby_raw
end KpzJumpAudit.FiniteLPP
