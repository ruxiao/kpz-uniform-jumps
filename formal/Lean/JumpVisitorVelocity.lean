import JumpActualVisitorWindow
import JumpUniformCharacteristicDrift

noncomputable section
open Classical MeasureTheory Set LPP.Profile LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- To pass from the finite preferred velocity to the true
characteristic velocity, translate the corridor at its terminal time
and enlarge both ends by the maximum drift across the slab. -/
theorem visitor_velocity_bad_subset {ι : Type*} {Bm : ℝ}
    (slope : ι→ℝ) (f : ∀ j,UniformTilt Bm (slope j))
    (t : ℤ) (T W : ℕ) (v v' L U b d A R S D : ℝ) (hD : 0≤ D)
    (hvel : |v-v'| *(T:ℝ)≤ D*W) :
    visitorTraceBad slope f t T v' L U b d A ((R+D)*W) S ⊆
    visitorTraceBad slope f t T v (L+(v'-v)*t-D*W) (U+(v'-v)*t+D*W) b d A (R*W) S := by
  intro ω hω
  obtain ⟨j,x,hvisit,hbad⟩ := hω
  let F := fun q=>(f j).profile q ω
  refine ⟨j,x,?_,?_⟩
  · obtain ⟨k,hk,hlo,hhi⟩ := hvisit
    have hkt : (k:ℝ)≤ T := by exact_mod_cast hk
    have hk0 : (0:ℝ)≤ k := by positivity
    have hmul := (mul_le_mul_of_nonneg_left hkt (abs_nonneg (v-v'))).trans hvel
    have he : |(v-v')*(k:ℝ)|≤ D*W := by
      rw [abs_mul,abs_of_nonneg hk0]
      exact hmul
    obtain ⟨h1,h2⟩ := abs_le.mp he
    change L≤ (backTrace F k t x:ℝ)-v'*((t:ℝ)-k) at hlo
    change (backTrace F k t x:ℝ)-v'*((t:ℝ)-k)≤ U at hhi
    refine ⟨k,hk,?_,?_⟩ <;> linarith only [hlo,hhi,h1,h2]
  ·
    intro H
    apply hbad
    refine ⟨?_,H.2⟩
    intro u w hu hw
    exact diameter_change_of_velocity (fun k=>(backTrace F (T-k) t x:ℝ)) T u w hu hw
      v v' D W R hD (by positivity) hvel (H.1 u w hu hw)

#print axioms visitor_velocity_bad_subset
end KpzJumpAudit.FiniteLPP
