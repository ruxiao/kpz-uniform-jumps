import JumpAncestorLowerFromWindow
import JumpAncestorPaddingChoice
import JumpAncestorWindowMeasurable

noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- The padded window-confinement estimate alone supplies an inverse-width
survival lower bound, with constants independent of n, in the same
unrestricted iid stationary-increment model. -/
theorem survival_lower_from_padded_windows (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ)
    (ν : ProbabilityMeasure State) (hν : RecoveringLaw (iidLaw μ) ν)
    (b d K κ γ C : ℝ) (hκ : 0<κ) (hγ : 0<γ) (hC : 0<C) (r : ℕ)
    (hW : ∀ n,0<timeWidth n (μ:Measure ℝᵒᵈ) b d K)
    (HG : ∀ (N n i : ℕ) (hn : 0<n) (hnN : n≤N)
      (hpad : i+preferredPos n (μ:Measure ℝᵒᵈ) b d+timeWidth n (μ:Measure ℝᵒᵈ) b d K+n≤N),
      n ≤ i →
      (let W := timeWidth n (μ:Measure ℝᵒᵈ) b d K
       let x1 := (N:ℝ)-preferredPos n (μ:Measure ℝᵒᵈ) b d-(i+W)
       8*(r:ℝ)^2*W+2*W+2*n ≤ x1 ∧ x1+W≤(N:ℝ)-3*n-16*(r:ℝ)^2*W) →
      ∀ z : ℝ,1≤z →
        ((ν:Measure State).prod ρ).real {s | ¬ancestorWindowBound hnN (μ:Measure ℝᵒᵈ) b d K κ z hpad
          (fromStationary N s.1) (fun y=>s.2 y-s.2 i)}≤C*exp (-γ*√z)) :
    ∃ c₀ : ℝ,0<c₀ ∧ ∀ n : ℕ,0<n→
      c₀≤(timeWidth n (μ:Measure ℝᵒᵈ) b d K:ℝ)*iidSurvivalRate μ ρ b d n := by
  let a := max 1 (2*C/γ)
  let z := a^2
  have ha : 1≤a := le_max_left _ _
  have hz : 1≤z := by unfold z; nlinarith only [ha, mul_nonneg (show 0≤a-1 by linarith) (show 0≤a+1 by linarith)]
  have hza : √z=a := by rw [show z=a^2 from rfl,Real.sqrt_sq (by linarith)]
  have h := (div_le_iff₀ hγ).mp (le_max_right 1 (2*C/γ))
  have he : C*exp (-γ*√z)≤1/2 := by
    rw [hza,show -γ*a=-(γ*a) by ring,Real.exp_neg,←div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).2
    have hexp := Real.add_one_le_exp (γ*a)
    linarith
  obtain ⟨L,hL⟩ := exists_nat_gt (2*(8+κ+2)*z/κ+1/2)
  refine ⟨(1/2)/(2*(L:ℝ)+1),by positivity,?_⟩
  intro n hn
  let W := timeWidth n (μ:Measure ℝᵒᵈ) b d K
  let c := preferredPos n (μ:Measure ℝᵒᵈ) b d
  let u := (c:ℝ)/n
  have hc : c≤n := preferredPos_le n _ b d
  have hu : 0≤u ∧ u≤1 := by
    unfold u
    exact ⟨by positivity,(div_le_one (by exact_mod_cast hn : (0:ℝ)<n)).2 (by exact_mod_cast hc)⟩
  obtain ⟨i,N,hi,_,hnN,hpad,hpad',_⟩ := ancestor_padding_choice n c W r L 1 1 hc hn u hu
    (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>Nat.zero_le _)
  let Q := (ν:Measure State).prod ρ
  let G : Set (State×AncInput) := {s | ancestorWindowBound hnN (μ:Measure ℝᵒᵈ) b d K κ z hpad
    (fromStationary N s.1) (fun y=>s.2 y-s.2 i)}
  have hG : MeasurableSet G := ancestorWindowBound_measurable hnN (μ:Measure ℝᵒᵈ) b d K κ z hpad
      (fun s : State×AncInput=>fromStationary N s.1) (fun s y=>s.2 y-s.2 i)
      (fun v=>((measurable_pi_apply v).comp (stationary_site_law N μ hν).measurable).comp measurable_fst)
      (fun y=>((measurable_pi_apply (y:ℤ)).comp measurable_snd).sub
        ((measurable_pi_apply (i:ℤ)).comp measurable_snd))
  have hbad : Q.real Gᶜ≤1/2 := (HG N n i hn hnN hpad hi hpad' z hz).trans he
  rw [measureReal_compl hG,probReal_univ] at hbad
  have hp : 1/2≤Q.real G := by linarith
  have H := survival_lower_from_window hn hnN μ ρ hρ ν hν b d K κ z (1/2) hκ hpad hi (hW n) L hL.le hp
  apply (div_le_iff₀ (by positivity : 0<2*(L:ℝ)+1)).mpr
  convert H using 1 <;> ring

#print axioms survival_lower_from_padded_windows
end KpzJumpAudit.FiniteLPP
