import JumpFreeCovIntegration
import JumpGoodEvent
import JumpTubeCard
import JumpFreeTubeBound

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

local instance : IsProbabilityMeasure (LPP.uniformWeights : Measure ℝᵒᵈ) :=
  inferInstanceAs (IsProbabilityMeasure LPP.uniformWeights)

/-- Actual free-score covariance on the deterministic tube, when the
three events each have the proved probabilities. The free optimizer is
selected only after all weights have been realized. -/
theorem uniform_free_tube_covariance (n : ℕ) (b d K κ z c : ℝ)
    (hκ : 0<κ) (hz : 2≤z) (hc : 0≤c) (hn : 1≤c/2*n)
    (hW : 0<timeWidth n (LPP.uniformWeights : Measure ℝᵒᵈ) b d K)
    (hpreferred : (1/2:ℝ) ≤
      (Measure.infinitePi (fun _ : Site n => (LPP.uniformWeights : Measure ℝᵒᵈ))).real
        {ω | -(2*timeScale n (LPP.uniformWeights : Measure ℝᵒᵈ) b d)≤freeScore n ω b d})
    (hraw : (Measure.infinitePi (fun _ : Site n => (LPP.uniformWeights : Measure ℝᵒᵈ))).real
      (finiteRawBad n c)≤1/8)
    (hstrip : (Measure.infinitePi (fun _ : Site n => (LPP.uniformWeights : Measure ℝᵒᵈ))).real
      (freePathExcess n (LPP.uniformWeights : Measure ℝᵒᵈ) b d K κ z)≤1/8) :
    let μ : Measure ℝᵒᵈ := LPP.uniformWeights
    let P := Measure.infinitePi fun _ : Site n => μ
    let B := tubeSites n ((preferredPos n μ b d:ℝ)/n) (2*z*(timeWidth n μ b d K:ℝ)/κ)
    (c/2)^3*n/64≤∫ ω,freeScore n ω b d*(∑ v ∈ B,uniformCentered (ω v)) ∂P := by
  dsimp only
  let μ : Measure ℝᵒᵈ := LPP.uniformWeights
  letI hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (LPP.uniformWeights : Measure ℝᵒᵈ))
  let P : Measure (Site n → ℝᵒᵈ) := Measure.infinitePi fun _ : Site n => μ
  letI hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Site n => μ))
  let A := timeScale n μ b d
  let W := timeWidth n μ b d K
  let v := (preferredPos n μ b d:ℝ)/n
  let B := tubeSites n v (2*z*(W:ℝ)/κ)
  let F (ω : Site n → ℝᵒᵈ) := freeScore n ω b d
  let E := {ω : Site n → ℝᵒᵈ | -(2*A)≤F ω}
  let C := finiteRawBad n c
  let D := freePathExcess n μ b d K κ z
  let H := E\(C∪D)
  let G (ω : Site n → ℝᵒᵈ) := ∑ v ∈ B,freeCovReward n b d ω v
  have hE : MeasurableSet E := measurableSet_le measurable_const (freeScore_measurable n b d)
  have hC : MeasurableSet C := measurableSet_finiteRawBad n c
  have hD : MeasurableSet D := measurableSet_freePathExcess n μ b d K κ z
  have hH : MeasurableSet H := hE.diff (hC.union hD)
  have hpH : (1/4:ℝ)≤P.real H := good_event_prob P E C D hE hC hD hpreferred hraw hstrip
  have hiG : Integrable G P := integrable_finsetSum _ fun v _ => (integral_freeCovReward n b d v).1
  have h0 : ∀ᵐ ω ∂P,0≤G ω := ae_of_all _ fun ω => Finset.sum_nonneg fun v _ => freeCovReward_nonneg n b d ω v
  have ha : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one n μ b d)
  have hmass : ∀ᵐ ω ∂P,ω∈H→(c/2)^3*n/8≤G ω := by
    filter_upwards [bounded_weights_ae n μ uniform_unit_ae] with ω hω hw
    have hwE : -(2*A)≤F ω := hw.1
    have hc' : ω∉C := fun h => hw.2 (Or.inl h)
    have hd' : ω∉D := fun h => hw.2 (Or.inr h)
    obtain ⟨y,hy⟩ := freeScore_attained n ω b d
    obtain ⟨p,hp⟩ := endpointScore_attained y ω b d
    have hmax := hy.trans hp
    have hlow : -z≤prefixScore ω b d p n/A := by
      apply (le_div_iff₀ ha).mpr
      have H1 := mul_le_mul_of_nonneg_right hz ha.le
      change -(2*A)≤freeScore n ω b d at hwE
      rw [hmax] at hwE
      linarith only [H1,hwE]
    apply freeCovReward_mass b d c hc hn ω hω hc' y p hmax B
    intro i hi
    let t : Fin (n+1) := ⟨i+1,by omega⟩
    have hbound := good_freePathExcess_tube μ b d K κ z hκ hW ω hd' y p hlow t
    apply (mem_tubeSites n v (2*z*(W:ℝ)/κ) _).mpr
    have ht : (vertex p (i+1)).1.val=i+1 := time_val (by omega)
    rw [ht]
    exact ⟨by omega,hbound⟩
  have hi := integral_linear_on_good P H hH G hiG h0 ((c/2)^3*n/8) (by positivity) hmass hpH
  have hF : MemLp F 2 P := uniform_free_memLp n b d
  have hg : MemLp uniformCentered 2 μ := MemLp.of_bound uniformCentered_measurable.aestronglyMeasurable 1
    (uniformCentered_bound.mono fun _ h => by simpa only [Real.norm_eq_abs] using h)
  have hmul (v : Site n) : Integrable (fun ω => F ω*uniformCentered (ω v)) P :=
    hF.integrable_mul (hg.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : Site n => μ) v))
  have he : (∫ ω,G ω ∂P)=2*(∫ ω,F ω*(∑ v ∈ B,uniformCentered (ω v)) ∂P) := by
    unfold G
    have hInt (s : Site n) : Integrable (fun ω => freeCovReward n b d ω s) P :=
      (integral_freeCovReward n b d s).1
    have hRec (s : Site n) :
        (∫ ω,freeCovReward n b d ω s ∂P)=2*(∫ ω,F ω*uniformCentered (ω s) ∂P) :=
      (integral_freeCovReward n b d s).2
    rw [integral_finsetSum B fun s _ => hInt s]
    simp_rw [hRec]
    rw [←Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun v _ => hmul v,Finset.mul_sum]
  rw [he] at hi
  change (c/2)^3*n/64≤∫ ω,F ω*(∑ v ∈ B,uniformCentered (ω v)) ∂P
  linarith only [hi]

#print axioms uniform_free_tube_covariance
end KpzJumpAudit.FiniteLPP
