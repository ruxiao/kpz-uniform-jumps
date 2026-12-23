import JumpAncestorIntegerStationary
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit

/-- The manuscript's anchored moment bound implies the all-increments
bound needed by the actual window confinement theorem, using precisely
stationarity of the reanchored input law (no independent increments). -/
theorem stationary_input_all_increments (ρ : Measure AncInput)
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) (B : ℝ)
    (hX : ∀ r : ℝ,1≤r→∀ k : ℕ,0<k→
      eLpNorm (fun s : AncInput=>s k) (ENNReal.ofReal r) ρ≤ENNReal.ofReal (B*r*Real.sqrt (k:ℝ))) :
    ∀ r : ℝ,1≤r→∀ (i : ℤ) (k : ℕ),0<k→
      eLpNorm ((fun s : AncInput=>s (i+k))-(fun s=>s i)) (ENNReal.ofReal r) ρ≤
        ENNReal.ofReal (B*r*Real.sqrt (k:ℝ)) := by
  intro r hr i k hk
  have h := eLpNorm_comp_measurePreserving (p:=ENNReal.ofReal r)
    (measurable_pi_apply (k:ℤ)).aestronglyMeasurable (hρ i)
  change eLpNorm (fun s : AncInput=>s ((k:ℤ)+i)-s i) (ENNReal.ofReal r) ρ =
    eLpNorm (fun s : AncInput=>s k) (ENNReal.ofReal r) ρ at h
  rw [add_comm (k:ℤ) i] at h
  exact h.le.trans (hX r hr k hk)

#print axioms stationary_input_all_increments
end KpzJumpAudit
