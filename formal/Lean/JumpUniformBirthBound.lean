import JumpUniformJointVisitor
import JumpBirthVisitorCount
import JumpBirthGlobal
import JumpUniformJumpGrid

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- (4.3) for all disjoint subintervals of one natural tilt window.
There are no hypotheses on separation probabilities or on packing. -/
theorem uniform_local_birth_bound (a e Bm : ℝ) (hae : a ≤ e) (hBm : 0 < Bm)
    (f : ∀ d : Icc a e, UniformTilt Bm d) :
    ∃ (r : ℕ) (ε K C₁ C₂ C₃ : ℝ), 10 ≤ r ∧ 0 < ε ∧ 0 ≤ K ∧
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ BirthScaleComparison a e r C₁ C₂ C₃ ∧
      LocalBirthBound f r ε K := by
  obtain ⟨r,ε,C₁,C₂,C₃,hr,hε,h₁,h₂,h₃,hs,H⟩ :=
    uniform_joint_visitor_compact a e Bm hae hBm f
  obtain ⟨K,hK,HK⟩ := H 1
  refine ⟨r,ε,K,C₁,C₂,C₃,hr,hε,hK,h₁,h₂,h₃,hs,?_⟩
  intro m k hm hmk d J inst lo hi hord hdis hclose
  cases isEmpty_or_nonempty J with
  | inl h => simpa using hK
  | inr h =>
    let g : J ⊕ J → Icc a e := Sum.elim lo hi
    let slope := fun j => (g j : ℝ)
    let F := fun j => f (g j)
    have hd (j : J ⊕ J) : |slope j - d| ≤ ε * birthScale m d / birthWidth r m d := by
      cases j with
      | inl j => exact (hclose j).1
      | inr j => exact (hclose j).2
    have hv := uniform_contact_interior d
    have hb := birthBox_rate_le_visitorMiddle slope F Sum.inl Sum.inr
      (fun j => hord j) (fun i j hne => hdis i j hne)
      m k (birthWidth r m d) hmk (uniformContact d) 0 ⟨hv.1.le,hv.2.le⟩
    have H' := HK m hm d slope F hd
    simp only [zero_add] at hb
    simp only [pow_one] at H'
    exact hb.trans H'

/-- Grid estimate (4.4) with no loss from the size of the grid. -/
theorem uniform_birth_grid_power (a e Bm : ℝ) (hae : a ≤ e) (hBm : 0 < Bm)
    (f : ∀ d : Icc a e, UniformTilt Bm d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ) (z : ℕ → Icc a e), Monotone z → ∀ k : ℕ,
      (∑ j ∈ Finset.range n, (LPP.iid LPP.uniformWeights).real
        (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)) ≤ C₀ * ((k:ℝ)+1)^(-(5:ℝ)/4) := by
  obtain ⟨r,ε,K,C₁,C₂,C₃,_,hε,hK,h₁,h₂,h₃,hs,hloc⟩ := uniform_local_birth_bound a e Bm hae hBm f
  exact birthGrid_power_of_local f hae r ε K C₁ C₂ C₃ hε hK h₁ h₂ h₃ hs hloc

theorem uniform_birth_grid_estimate (a e : ℝ) (hae : a ≤ e) : UniformBirthGridEstimate a e := by
  obtain ⟨Bm,hBm,H⟩ := uniform_stationary_profile_compact a e hae
  have h (j : Icc a e) : Nonempty (UniformTilt Bm j) := by
    obtain ⟨ν,B,hν,hlim,hrep,hb,hm,_,_⟩ := H j j.property
    exact ⟨⟨ν,B,hν,hlim,hrep,hb,hm⟩⟩
  let f : ∀ j : Icc a e, UniformTilt Bm j := fun j => Classical.choice (h j)
  obtain ⟨C₀,_,hpow⟩ := uniform_birth_grid_power a e Bm hae hBm f
  exact ⟨Bm,f,summableBirthBound_of_power f C₀ hpow⟩

#print axioms uniform_local_birth_bound
#print axioms uniform_birth_grid_power
#print axioms uniform_birth_grid_estimate
end KpzJumpAudit.FiniteLPP
