import JumpTubeBand
import JumpPairStretched
import JumpUniformJumpMass

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

open LPP
namespace UniformBusemannFamily

variable (F : UniformBusemannFamily)

/-- No grid-tail hypothesis is needed. All the slope families used to
prove the estimate are realized in the original iid environment. -/
theorem uniform_grid_stretched : F.JGridStretched := by
  intro a b hab
  obtain ⟨Bm,hBm,H⟩ := uniform_stationary_profile_compact a b hab
  have h (j : Icc a b) : Nonempty (UniformTilt Bm j) := by
    obtain ⟨ν,B,hν,hlim,hrep,hb,hm,_,_⟩ := H j j.property
    exact ⟨⟨ν,B,hν,hlim,hrep,hb,hm⟩⟩
  let f : ∀ j : Icc a b, UniformTilt Bm j := fun j => Classical.choice (h j)
  exact tubeGridTail_of_age F f hab hBm (uniform_age_grid_tail f hab hBm)

variable {a b : ℝ}

theorem JRight_stretched (hab : a ≤ b) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧ ∀ x : LPP.Site,
      (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
        {ω | t ≤ (jumpCount (F.JRight x ω) a b : ℝ)} ≤ C * exp (-γ*t^β)) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable
        (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)^q) (iid uniformWeights) := by
  obtain ⟨p₀,m,D,K,c,hm,hD,hK,hc,H⟩ := F.uniform_grid_stretched a b hab
  exact F.JRight_stretched_of_grid hab p₀ m hm hD hK.le hc H

/-- The bound counts discontinuities in the closed interval. It applies
also to the spatial increment profile after the change of coordinates. -/
theorem JRight_actual_stretched (hab : a ≤ b) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧ ∀ x : LPP.Site,
      (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
        {ω | t ≤ ((jumpPoints (F.JRight x ω) a b).ncard : ℝ)} ≤ C * exp (-γ*t^β)) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable
        (fun ω => ((jumpPoints (F.JRight x ω) a b).ncard : ℝ)^q) (iid uniformWeights) := by
  obtain ⟨C,γ,β,hC,hγ,hβ,h⟩ := F.JRight_stretched hab
  refine ⟨C,γ,β,hC,hγ,hβ,?_⟩
  intro x
  constructor
  · intro t ht
    refine le_trans ?_ ((h x).1 t ht)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [F.JRight_step] with ω hs hω
    simpa only [Set.mem_ofPred_eq,(hs x).jumpCount_eq] using hω
  · intro q hq
    refine ((h x).2 q hq).congr ?_
    filter_upwards [F.JRight_step] with ω hs
    rw [(hs x).jumpCount_eq]

#print axioms uniform_grid_stretched
#print axioms JRight_stretched
#print axioms JRight_actual_stretched
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
