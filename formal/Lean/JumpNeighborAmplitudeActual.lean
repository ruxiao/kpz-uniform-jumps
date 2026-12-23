import JumpNeighborDeficit

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- One-sided amplitude comparison for two actual Uniform contacts,
using only the already verified shape-width and variance-width
relations, and the local slope sensitivity. -/
theorem uniform_neighbor_amplitude_lower (d e : ℝ) (T r : ℕ) (hT : 0<T)
    (L U C₂ C₃ c C : ℝ) (hL : 0<L) (hU : 0<U) (hC₂ : 0<C₂) (hC₃ : 0<C₃) (hc : 0<c) (hC : 0<C) :
    let μ := LPP.uniformWeights
    let A := fun d=>timeScale T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d
    let W := fun d=>(timeWidth T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d ((r:ℝ)^4):ℝ)
    let v := uniformContact
    let D := 1+C*C₃*(1/L+c)
    let k := min 1 (L/(U*C₂*C₃)/D)
    (∀ f∈({d,e}:Set ℝ), (A f)^2≤C₂*W f ∧ W f≤C₃*(A f)^2 ∧
        L*T*deficitWidth μ f (A f/T)≤W f ∧ W f≤U*T*deficitWidth μ f (A f/T)) →
      |v e-v d|≤c*W d/T → |e-d|≤C/A d → k*A d≤A e := by
  dsimp only
  intro H hnear hslope
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  let A := fun d=>timeScale T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d
  let W := fun d=>(timeWidth T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d ((r:ℝ)^4):ℝ)
  let v := uniformContact
  let D := 1+C*C₃*(1/L+c)
  let k := min 1 (L/(U*C₂*C₃)/D)
  have hTr : 0<(T:ℝ) := by exact_mod_cast hT
  have hA (f : ℝ) : 0<A f := zero_lt_one.trans_le (timeScale_ge_one T _ _ _)
  obtain ⟨hd₂,hd₃,hdL,hdU⟩ := H d (by simp)
  obtain ⟨he₂,he₃,heL,heU⟩ := H e (by simp)
  change (A d)^2≤C₂*W d at hd₂
  change W d≤C₃*(A d)^2 at hd₃
  change L*T*deficitWidth μ d (A d/T)≤W d at hdL
  change W d≤U*T*deficitWidth μ d (A d/T) at hdU
  change (A e)^2≤C₂*W e at he₂
  change W e≤C₃*(A e)^2 at he₃
  change L*T*deficitWidth μ e (A e/T)≤W e at heL
  change W e≤U*T*deficitWidth μ e (A e/T) at heU
  have hWd : 0<W d := pos_of_mul_pos_right ((sq_pos_of_pos (hA d)).trans_le hd₂) hC₂.le
  have hWe : 0<W e := pos_of_mul_pos_right ((sq_pos_of_pos (hA e)).trans_le he₂) hC₂.le
  have hnear' : |v e-v d|≤c*W d/T := hnear
  have hslope' : |e-d|≤C/A d := hslope
  have hD : 1≤D := by unfold D; linarith [show 0≤C*C₃*(1/L+c) by positivity]
  have hD' : 0<D := by linarith
  let s := A d/T
  let t := A e/T
  let Z := deficitWidth μ d s
  let Z' := deficitWidth μ e t
  have hs : 0<s := div_pos (hA d) hTr
  have ht : 0<t := div_pos (hA e) hTr
  have hZ : Z≤W d/(L*T) := (le_div_iff₀ (by positivity : 0<L*T)).2 (by simpa [mul_comm] using hdL)
  have hbound : s+(C/A d)*(Z+c*W d/T)≤D*s := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hZ (c*W d/T)) (div_nonneg hC.le (hA d).le)
    have h₂ : s+C/A d*(Z+c*W d/T)≤s+C/A d*(W d/(L*T)+c*W d/T) := by linarith only [h₁]
    have heq : s+C/A d*(W d/(L*T)+c*W d/T)=s+(C/A d)*((1/L+c)/T)*W d := by field_simp <;> ring
    rw [heq] at h₂
    have hf : 0≤(C/A d)*((1/L+c)/T) := mul_nonneg (div_nonneg hC.le (hA d).le) (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hd₃ hf
    have h₃ : s+(C/A d)*((1/L+c)/T)*W d≤s+(C/A d)*((1/L+c)/T)*(C₃*(A d)^2) := by linarith only [h₄]
    calc
      _≤_ := h₂.trans h₃
      _=D*s := by unfold D s;field_simp <;> ring
  have hinc := neighboring_deficit_inclusion μ hμ d e (v d) (v e) s (c*W d/T) (C/A d) hs.le (by positivity) (div_nonneg hC.le (hA d).le)
    (uniformContact_spec d).1 (uniformContact_spec e).1 (uniformContact_spec d).2 (uniformContact_spec e).2 hslope' hnear'
  have hZle : Z≤deficitWidth μ e (D*s) := by
    apply deficitWidth_le μ hμ d s _ hs.le
    intro x hx y hy
    have hx' := hinc hx
    have hy' := hinc hy
    exact distance_le_deficitWidth μ e (D*s) x y ⟨hx'.1,hx'.2.trans hbound⟩ ⟨hy'.1,hy'.2.trans hbound⟩
  have hZratio := hZle.trans (deficitWidth_compare μ hμ e t (D*s) ht (by positivity))
  let X := A e/A d
  have hX : 0<X := div_pos (hA e) (hA d)
  have heq : D*s/t=D/X := by unfold s t X;field_simp <;> ring
  rw [heq] at hZratio
  have hn : 0≤max 1 (D/X) := zero_le_one.trans (le_max_left _ _)
  have HW : W d≤(U/L)*max 1 (D/X)*W e := by
    have H₁ := (hdU.trans (mul_le_mul_of_nonneg_left hZratio (by positivity : 0≤U*T)))
    have H₂ := mul_le_mul_of_nonneg_left heL (by positivity : 0≤U/L*max 1 (D/X))
    exact H₁.trans (by convert H₂ using 1 <;> field_simp <;> ring)
  have hPow : L/(U*C₂*C₃)≤X^2*max 1 (D/X) := by
    have H₁ := hd₂.trans (mul_le_mul_of_nonneg_left HW hC₂.le)
    have H₂ : (A d)^2≤C₂*(U/L*max 1 (D/X))*(C₃*(A e)^2) := by
      calc
        (A d)^2≤C₂*(U/L*max 1 (D/X)*W e) := H₁
        _=C₂*(U/L*max 1 (D/X))*W e := by ring
        _≤_ := mul_le_mul_of_nonneg_left he₃ (by positivity)
    apply (div_le_iff₀ (by positivity : 0<U*C₂*C₃)).2
    have hEq : (X^2*max 1 (D/X))*(U*C₂*C₃)
        = (C₂*(U/L*max 1 (D/X))*(C₃*(A e)^2))*L/(A d)^2 := by
      unfold X
      field_simp <;> ring
    rw [hEq]
    apply (le_div_iff₀ (sq_pos_of_pos (hA d))).2
    simpa only [mul_comm L ((A d)^2)] using mul_le_mul_of_nonneg_right H₂ hL.le
  have Hk := neighboring_amplitude_lower X (L/(U*C₂*C₃)) D hX (by positivity) hD hPow
  change k*A d≤A e
  exact (le_div_iff₀ (hA d)).1 Hk

#print axioms uniform_neighbor_amplitude_lower
end KpzJumpAudit.FiniteLPP
