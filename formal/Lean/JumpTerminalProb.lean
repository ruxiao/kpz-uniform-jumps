import JumpTerminalMeas
import JumpBothStripExp

noncomputable section
open MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Actual terminal confinement failure: either of the two maxima,
or any of their maximizing paths violates the explicit bound. -/
def terminalBad {N T t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (μ : Measure ℝᵒᵈ) (p q K κ z : ℝ) : Set State :=
  let A := timeScale T μ q (p-q)
  let W := timeWidth T μ q (p-q) K
  let v := (preferredPos T μ q (p-q):ℝ)/T
  {s | ¬ ∀ useInput : Bool,
    let M := terminalMaxScore ht hj hpad p q μ useInput s;
    -z≤M/A ∧ M/A≤2*z+κ/2 ∧
      (∀ (y : Fin (h+1)) (P : Path h y),
        let a := terminalSeg N t h j ht hj hpad y;
        terminalScore ht hj hpad p q μ useInput s y=M →
        prefixScore (Seg.env a (fromStationary N s)) q (p-q) P h=Seg.score a (fromStationary N s) q (p-q) →
        ∀ i j' : ℕ, i≤ h → j'≤ h →
          |Seg.pathMoving a P v i-Seg.pathMoving a P v j'|≤(6*z/κ+1)*W)}

theorem conditionB_terminal_confinement (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d D : ℝ) (hD : 0<D) :
    ∃ (r : ℕ) (ν : ProbabilityMeasure State) (c C B : ℝ),10≤r ∧ 0<c ∧ 0<C ∧ 0<B ∧
      RecoveringLaw (iidLaw μ) ν ∧
      (∀ x,Integrable (fromZero x) (ν : Measure State)) ∧
      (∀ x y : LPP.Site, (∫ s,increment s x y ∂(ν : Measure State)) =
        label μ d*(y-x).1 + price μ (label μ d)*(y-x).2) ∧
      (∀ (x u : LPP.Site),u=(1,0) ∨ u=(0,1) ∨ u=(1,-1) → ∀ a : ℝ,1≤a → ∀ k : ℕ,
        eLpNorm (centeredMax (label μ d) (price μ (label μ d)) x u k)
          (ENNReal.ofReal a) (ν : Measure State)≤ENNReal.ofReal (B*a*√(k:ℝ))) ∧
      ∀ (N T t h j : ℕ) (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N), t+h≤T → 0<T → T≤N →
      ∀ z : ℝ,1≤z →
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
      let A := timeScale T (μ : Measure ℝᵒᵈ) b d
      let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
      let v := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T
      let x0 := (j:ℝ)-v*(t+h)
      let x1 := (N:ℝ)-v*T-(x0+W)
      √(W:ℝ)≤D*A → (T:ℝ)≤x0 →
      8*(r:ℝ)^2*W+2*W+2*T≤x1 ∧ x1+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W →
      (ν : Measure State).real (terminalBad (T:=T) ht hj hpad (μ : Measure ℝᵒᵈ)
        (label μ d) b K κ z)≤C*exp (-c*√z) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨r,hr,hκ,hrate,hstart,hterm⟩ := conditionB_bothStrip_exponential μ hμ d
  let b := LPP.Landscape.intercept (simplex μ) d
  let p := label μ d
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  have hp : p-b=d := by unfold p b; rw [←price_label hμ d]; exact slope_label hμ d
  have hb : price μ p=b := price_label hμ d
  have hκ' : 0<κ := hκ
  have hrate' : 0<rate := hrate
  obtain ⟨B,hB,hfield⟩ := directional_field hμ (mean_lt_label hμ d) le_rfl
  obtain ⟨ν,field,hν,hh,hi,he,hs,hcontact,hrep,hmax⟩ := hfield p (by simp [p])
  obtain ⟨c₀,C₀,hc₀,hC₀,hbar⟩ := directional_barrier_of_moments p (price μ p) (1,-1) B D (κ/4)
    hB hD (by positivity) (fun x a ha k => hmax x (1,-1) (Or.inr (Or.inr rfl)) a ha k)
  obtain ⟨γ,hγ,hlower⟩ := stationary_preferred_lower μ hμ d
  let c := min c₀ (min γ rate)
  let C := C₀+exp (1/2)+300*exp (2*rate)
  have hc : 0<c := lt_min hc₀ (lt_min hγ hrate')
  have hc0 : c≤c₀ := min_le_left _ _
  have hcγ : c≤γ := (min_le_right _ _).trans (min_le_left _ _)
  have hcr : c≤rate := (min_le_right _ _).trans (min_le_right _ _)
  have hC : 0<C := by unfold C;positivity
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hK : 3≤K := by
    have H : (10:ℝ)≤r := by exact_mod_cast hr
    have HH := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) H 4
    norm_num at HH
    exact (by norm_num : (3:ℝ)≤10000).trans HH
  refine ⟨r,ν,c,C,B,hr,hc,hC,hB,hν,hi,he,hmax,?_⟩
  intro N T t h j ht hj hpad htT hT hTN z hz
  dsimp only
  intro hWA hx0 hpad'
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  let v := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T
  let x0 := (j:ℝ)-v*(t+h)
  let E := {s | fromStationary N s ∈ normalizedTerminalStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z}
  let F := directionalBarrierEvent p b (reflectedAt t (j-preferredPos h (μ : Measure ℝᵒᵈ) b d)) (1,-1) W A (κ/4) z
  let a := terminalSeg N t h j ht hj hpad (preferredY h (μ : Measure ℝᵒᵈ) b d)
  let G := {s | Seg.score a (fromStationary N s) b d≤ -z*A}
  have hE : (ν : Measure State).real E≤300*exp (2*rate)*exp (-rate*z) := by
    rw [show E={s | fromStationary N s∈normalizedTerminalStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z} from rfl,
      terminalStrip_on_stationary N T μ hν]
    exact hterm N T hT hTN x0 z hz hx0 hpad'
  have hW : 0<W := @timeWidth_pos T (μ : Measure ℝᵒᵈ) hd hμ' b d K (by linarith : 1≤K)
  have hF : (ν : Measure State).real F≤C₀*exp (-c₀*√z) := by
    unfold F
    rw [←hb]
    exact hbar _ W A z hW hWA hz
  have hG : (ν : Measure State).real G≤exp (1/2)*exp (-γ*z) :=
    hlower hν N T t h j ht hj hpad (by omega) z (by linarith)
  have hsub : terminalBad (T:=T) ht hj hpad (μ : Measure ℝᵒᵈ) p b K κ z ⊆ E∪(F∪G) := by
    intro s hs'
    by_contra! hnot
    have hnE : s ∉ E := fun H => hnot (Or.inl H)
    have hnF : s ∉ F := fun H => hnot (Or.inr (Or.inl H))
    have hnG : s ∉ G := fun H => hnot (Or.inr (Or.inr H))
    apply hs'
    intro useInput
    have H := @terminal_good_bounds N T t h j ht hj hpad htT hT (μ : Measure ℝᵒᵈ) hd hμ'
      p b K κ x0 z hK hκ' (by linarith) s useInput
      (by rw [hp];exact hnE) (by rw [hp];exact hnF)
      (by rw [hp];exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩)
      (by rw [hp]; exact (lt_of_not_ge hnG).le)
    exact H
  have hsq : √z≤z := (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith only [mul_nonneg (show 0≤z by linarith) (show 0≤z-1 by linarith)]⟩
  have hexp (a : ℝ) (ha : c≤a) (ha0 : 0≤a) : exp (-a*z)≤exp (-c*√z) := by
    apply exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right ha (sqrt_nonneg z)
    have H' := mul_le_mul_of_nonneg_left hsq ha0
    linarith only [H,H']
  have hF' := hF.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hc0 (sqrt_nonneg z)] : -c₀*√z≤-c*√z)) hC₀.le)
  have hE' := hE.trans (mul_le_mul_of_nonneg_left (hexp rate hcr hrate'.le) (by positivity))
  have hG' := hG.trans (mul_le_mul_of_nonneg_left (hexp γ hcγ hγ.le) (by positivity))
  change (ν : Measure State).real (terminalBad (T:=T) ht hj hpad (μ : Measure ℝᵒᵈ) p b K κ z)≤_
  calc
    _ ≤ (ν : Measure State).real (E∪(F∪G)) := measureReal_mono hsub
    _ ≤ (ν : Measure State).real E+((ν : Measure State).real F+(ν : Measure State).real G) :=
      (measureReal_union_le E (F∪G)).trans (add_le_add_right (measureReal_union_le F G) _)
    _ ≤ C*exp (-c*√z) := by unfold C; nlinarith only [hE',hF',hG']

#print axioms conditionB_terminal_confinement
end KpzJumpAudit.FiniteLPP
