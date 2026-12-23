import JumpActualFutureNoise
import JumpPositiveNoiseAncestor

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory LPP LPP.Stationary LPP.Profile LPP.Directional
namespace KpzJumpAudit
open FiniteLPP

/-- The actual stationary backwards parent, with the same tie rule
as the integer ancestry model. -/
def stationaryParent (s : State) (n : ℕ) (x : ℤ) : ℤ :=
  if H (n:ℤ) s (x-1) < H (n:ℤ) s x then x else x-1

def stationaryAncestor (s : State) : ℕ→ℤ→ℤ
| 0,x=>x
| n+1,x=>stationaryAncestor s n (stationaryParent s n x)

theorem stationaryAncestor_measurable (n : ℕ) (x : ℤ) :
    Measurable (fun s=>stationaryAncestor s n x) := by
  have HP (t : ℕ) (i : ℤ) : Measurable (fun s=>stationaryParent s t i) :=
    Measurable.ite (measurableSet_lt ((measurable_pi_apply (i-1)).comp (measurable_H t))
      ((measurable_pi_apply i).comp (measurable_H t))) measurable_const measurable_const
  induction n generalizing x with
  | zero=>exact measurable_const
  | succ n ih=>exact measurable_int_select (fun i s=>stationaryAncestor s n i) ih _ (HP n x)

/-- Centered max-plus evolution is exactly the actual stationary
arrival rule. The positive-time indexing excludes the initial row. -/
theorem stationary_intValue (s : State) (hs : ∀ t, H t s=update (W t s) (H (t-1) s))
    (b d : ℝ) :
    ∀ n x,intValue (centeredProfile d s) (liftPositiveNoise (positiveFutureNoise s)) b d n x=
      H n s x-d*x-b*n := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [intValue,centeredProfile,Z,pinned_layer_zero,Nat.cast_zero,mul_zero,sub_zero]
  | succ n ih =>
    intro x
    rw [intValue,ih,ih]
    have h₁ : H (↑(n+1):ℤ) s x=W (↑(n+1):ℤ) s x+max (H n s (x-1)) (H n s x) := by
      rw [hs]
      simp only [update,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [h₁]
    have h₂ : liftPositiveNoise (positiveFutureNoise s) (n+1) x=W (↑(n+1):ℤ) s x := by
      simp [liftPositiveNoise,positiveFutureNoise]
    rw [h₂]
    rw [show H (n:ℤ) s (x-1)-d*(↑(x-1):ℝ)-b*n-d=H n s (x-1)-(d*x+b*n) by push_cast;ring,
      show H (n:ℤ) s x-d*x-b*n=H n s x-(d*x+b*n) by ring,max_sub_sub_right,max_comm (H n s x)]
    push_cast
    ring

theorem stationary_intAncestor (s : State) (hs : ∀ t, H t s=update (W t s) (H (t-1) s))
    (b d : ℝ) : ∀ n x,positiveAncestor b d n (centeredProfile d s,positiveFutureNoise s) x=
      stationaryAncestor s n x := by
  unfold positiveAncestor
  dsimp only
  intro n
  induction n with
  | zero=>intro x;rfl
  | succ n ih=>
    intro x
    rw [intAncestor,stationaryAncestor,ih]
    unfold intParent stationaryParent
    rw [stationary_intValue s hs,stationary_intValue s hs]
    have he : H (n:ℤ) s (x-1)-d*(↑(x-1):ℝ)-b*n-d < H n s x-d*x-b*n ↔
        H n s (x-1)<H n s x := by
      push_cast
      constructor <;> intro h <;> linarith
    simp only [he]

/-- The probability of two adjacent stationary terminals having
different actual ancestors equals the audited independent-input
unrestricted survival rate. -/
theorem stationary_survival_rate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} {v : ℝ} (hν : RecoveringLaw (iidLaw μ) ν)
    (hv : v∈Ioo (0:ℝ) 1) (hlim : DirectionalLimit ν v) (b d : ℝ) (n : ℕ) :
    (ν:Measure State).real {s | stationaryAncestor s n 0≠stationaryAncestor s n 1} =
      iidSurvivalRate μ (centeredProfileLaw ν d) b d n := by
  let f : State→AncState := fun s=>(centeredProfile d s,positiveFutureNoise s)
  have hf := centeredProfile_future_preserving hν hv hlim d
  let E : Set AncState := {s | positiveAncestor b d n s 0≠positiveAncestor b d n s 1}
  have hE : MeasurableSet E := (measurableSet_eq_fun (positiveAncestor_measurable b d n 0)
    (positiveAncestor_measurable b d n 1)).compl
  have he : {s | stationaryAncestor s n 0≠stationaryAncestor s n 1} =ᵐ[(ν:Measure State)] f ⁻¹' E := by
    filter_upwards [H_update hν] with s hs
    change (stationaryAncestor s n 0≠stationaryAncestor s n 1) ↔
      (positiveAncestor b d n (f s) 0≠positiveAncestor b d n (f s) 1)
    change (stationaryAncestor s n 0≠stationaryAncestor s n 1) ↔
      (positiveAncestor b d n (centeredProfile d s,positiveFutureNoise s) 0≠positiveAncestor b d n (centeredProfile d s,positiveFutureNoise s) 1)
    rw [stationary_intAncestor s hs,stationary_intAncestor s hs]
  rw [measureReal_congr he]
  have hpre := congrArg ENNReal.toReal (hf.measure_preimage hE.nullMeasurableSet)
  exact hpre.trans (positiveAncestor_survival_eq μ (centeredProfileLaw ν d) (centeredProfile_shift_preserving hν d) b d n)

#print axioms stationary_intValue
#print axioms stationary_intAncestor
#print axioms stationary_survival_rate
end KpzJumpAudit
