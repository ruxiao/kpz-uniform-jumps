import JumpUniformNeighborWidthShared
import JumpUniformEndpointShared
import JumpSlopeRadiusInverse
import JumpUniformWidthPowerShared
import JumpCompactAncestorCountTail
import JumpCompactSurvivalFromTail
import JumpUniformStationaryProfile
import JumpCompactStationaryWindowTail
import JumpUniformCharacteristicDrift

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- §18.2 in both directions using a SINGLE common strip scale r.
Finite-time actual Uniform widths are comparable for close contacts,
and a deterministic slope radius implies the contact radius. -/
theorem uniform_shared_scale_bundle (a e : ℝ) (hae : a≤e) :
    ∃ r : ℕ,10≤r ∧ (∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r) ∧
      (∃ C₁ C₂ C₃ : ℝ,0<C₁ ∧ 0<C₂ ∧ 0<C₃ ∧ ∀ d∈Icc a e,∀ T : ℕ,0<T→
        let μ := LPP.uniformWeights
        let b := intercept (simplex μ) d
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
        (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2) ∧
      (∀ B : ℝ,1≤B → ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧ ∀ d∈Icc a e,
        let μ := LPP.uniformWeights
        let b := intercept (simplex μ) d
        let K := (r:ℝ)^4
        ∀ T : ℕ,T₀≤T →
          let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
          let A := timeScale T (μ:Measure ℝᵒᵈ) b d
          ∃ M : ℕ,∀ N i : ℕ,M≤ i→i+W+M≤N →
            p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
              (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ) ∧
      (∃ D : ℝ,0<D ∧ ∀ d∈Icc a e,∀ T : ℕ,0<T→
        let μ := LPP.uniformWeights
        let b := intercept (simplex μ) d
        let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
        |(T:ℝ)*uniformContact d-preferredPos T (μ:Measure ℝᵒᵈ) b d|≤D*W) ∧
      (∃ K γw Cw Bm : ℝ,0<K ∧ 0<γw ∧ 0<Cw ∧ 0<Bm ∧ ∀ d∈Icc a e,
        ∃ (ν : ProbabilityMeasure LPP.Stationary.State) (Bf : BusemannField),
          LPP.Stationary.RecoveringLaw (LPP.Stationary.iidLaw LPP.uniformWeights) ν ∧
          LPP.Profile.DirectionalLimit ν (uniformContact d) ∧
          Represents LPP.uniformWeights (label LPP.uniformWeights d) ν Bf ∧
          BusemannLimit LPP.uniformWeights (uniformContact d) Bf ∧
          LPP.Profile.MaxBound LPP.uniformWeights (label LPP.uniformWeights d) ν Bm ∧
          (∀ n : ℕ,0<n→
            let b := intercept (simplex LPP.uniformWeights) d
            let W := (timeWidth n (LPP.uniformWeights:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
            W*(ν:Measure LPP.Stationary.State).real {s | stationaryAncestor s n 0≠stationaryAncestor s n 1}≤K) ∧
          let μ := LPP.uniformWeights
          let b := intercept (simplex μ) d
          let H := (r:ℝ)^4
          let ξ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
          ∀ (N T i : ℕ) (hT : 0<T) (hTN : T≤N)
            (hpad : i+preferredPos T (μ:Measure ℝᵒᵈ) b d+timeWidth T (μ:Measure ℝᵒᵈ) b d H+T≤N),
            T≤ i →
            (let W := timeWidth T (μ:Measure ℝᵒᵈ) b d H
             let x1 := (N:ℝ)-preferredPos T (μ:Measure ℝᵒᵈ) b d-(i+W)
             8*(r:ℝ)^2*W+2*W+2*T≤x1 ∧ x1+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
          ∀ z : ℝ,1≤z →
            (ν:Measure LPP.Stationary.State).real {s | ¬ancestorWindowBound hTN (μ:Measure ℝᵒᵈ) b d H ξ z hpad
              (fromStationary N s) (pinnedStationaryInput (label μ d) b i s)}≤Cw*Real.exp (-γw*Real.sqrt z)) ∧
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
  obtain ⟨B,hB,Hstationary⟩ := uniform_stationary_profile_compact a' e' ha'e'
  obtain ⟨γw,Cw,hγw,hCw,Hwin⟩ :=
    uniform_stationary_window_tail_compact a' e' ha'e' r hr hs C₃ hC₃
      (fun d hd T hT=>(Hscale d hd T hT).2.2.1) B hB
  obtain ⟨L₀,Q,hQ,hL₀,γ,Ct,δ,hγ,hCt,hδ,hδ',HT⟩ :=
    uniform_ancestor_count_tail_compact a' e' ha'e' r hr hs C₁ C₂ C₃ L U hC₁ hC₂ hC₃ hL hU Hscale Hloss B hB
  obtain ⟨Ka,hKa,HKa⟩ := survival_upper_from_count_tail_uniform γ Ct δ hγ hCt.le hδ hδ' Q L₀ hQ hL₀
  have Hsurv : ∀ d∈Icc a e, ∃ (ν : ProbabilityMeasure LPP.Stationary.State) (Bf : BusemannField),
    LPP.Stationary.RecoveringLaw (LPP.Stationary.iidLaw μ) ν ∧
    LPP.Profile.DirectionalLimit ν (uniformContact d) ∧
    Represents μ (label μ d) ν Bf ∧ BusemannLimit μ (uniformContact d) Bf ∧
    LPP.Profile.MaxBound μ (label μ d) ν B ∧
    (∀ n : ℕ,0<n→
      let b := intercept (simplex μ) d
      let W := (timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      W*(ν:Measure LPP.Stationary.State).real {s | stationaryAncestor s n 0≠stationaryAncestor s n 1}≤Ka) ∧
    let b := intercept (simplex μ) d
    let H := (r:ℝ)^4
    let ξ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
    ∀ (N T i : ℕ) (hT : 0<T) (hTN : T≤N)
      (hpad : i+preferredPos T (μ:Measure ℝᵒᵈ) b d+timeWidth T (μ:Measure ℝᵒᵈ) b d H+T≤N),
      T≤ i →
      (let W := timeWidth T (μ:Measure ℝᵒᵈ) b d H
       let x1 := (N:ℝ)-preferredPos T (μ:Measure ℝᵒᵈ) b d-(i+W)
       8*(r:ℝ)^2*W+2*W+2*T≤x1 ∧ x1+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
    ∀ z : ℝ,1≤z →
      (ν:Measure LPP.Stationary.State).real {s | ¬ancestorWindowBound hTN (μ:Measure ℝᵒᵈ) b d H ξ z hpad
        (fromStationary N s) (pinnedStationaryInput (label μ d) b i s)}≤Cw*Real.exp (-γw*Real.sqrt z) := by
    intro d hd
    have hd' : d∈Icc a' e' := ⟨ha'.trans hd.1,hd.2.trans he'⟩
    obtain ⟨ν,Bf,hν,hlim,hrep,hBuse,hmax,hshift,hmom⟩ := Hstationary d hd'
    refine ⟨ν,Bf,hν,hlim,hrep,hBuse,hmax,?_,Hwin d hd' ν hν hmax⟩
    intro n hn
    let b := intercept (simplex μ) d
    let W := fun n=>timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
    have H := HKa μ (centeredProfileLaw ν d) hshift b d W (HT d hd' (centeredProfileLaw ν d) hshift hmom) n hn
    dsimp only
    rw [stationary_survival_rate hν ((uniformSlopeIso.symm (OrderDual.toDual d)).property) hlim b d n]
    exact H
  have HS' : ∀ d∈Icc a e,SharedStripBound μ d r := fun d hd=>hs d ⟨ha'.trans hd.1,hd.2.trans he'⟩
  obtain ⟨D,hD,Hdrift⟩ := uniform_preferred_contact_drift a e r hr HS'
  have Hsc : ∀ d∈Icc a e,∀ T : ℕ,0<T→
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 := by
    intro d hd T hT
    have H := Hscale d ⟨ha'.trans hd.1,hd.2.trans he'⟩ T hT
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  obtain ⟨κ,cp,Cp,hκ,hκ',hcp,hCp,Hpow⟩ :=
    uniform_width_power_both_on_scales a' e' ha'e' r hr hs C₁ C₂ C₃ L U hC₁ hC₂ hC₃ hL hU Hscale Hloss
  obtain ⟨T₁,c₀,B₁,B₂,C,hc₀,hB₁,hB₂,hC,Hwidth⟩ :=
    uniform_neighbor_width_on_scales a e a' e' ε hae ha' he' hε Hnear r C₂ C₃ L U hC₂ hC₃ hL hU
      (fun d hd T hT=>(Hscale d hd T hT).2)
  have Hscale' := fun d (hd:d∈Icc a e) T hT=>Hscale d (show d∈Icc a' e' from ⟨ha'.trans hd.1,hd.2.trans he'⟩) T hT
  obtain ⟨T₂,c,K,C',hc,hcc,hK,hC',Hend⟩ :=
    uniform_neighbor_endpoint_on_scales a e hae r C₁ C₂ C₃ L U c₀ hC₁ hC₂ hC₃ hL hU hc₀ Hscale'
  refine ⟨r,hr,HS',⟨C₁,C₂,C₃,hC₁,hC₂,hC₃,Hsc⟩,?_,⟨D,hD,Hdrift⟩,⟨Ka,γw,Cw,B,hKa,hγw,hCw,hB,Hsurv⟩,κ,cp,Cp,hκ,hκ',hcp,hCp,(fun d hd=>Hpow d ⟨ha'.trans hd.1,hd.2.trans he'⟩),max T₁ (max T₂ 1),c,K/2,B₁,B₂,C,hc,by positivity,hB₁,hB₂,hC,?_⟩
  · intro B' hB'
    obtain ⟨T₀,p,hp,HL⟩ := Hloss B' hB'
    exact ⟨T₀,p,hp,fun d hd=>HL d ⟨ha'.trans hd.1,hd.2.trans he'⟩⟩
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
    convert hf using 1 <;> ring

#print axioms uniform_shared_scale_bundle
end KpzJumpAudit.FiniteLPP
