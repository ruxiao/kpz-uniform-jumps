import JumpActualTiltState
import JumpStationaryMean
import JumpWinnerOptimal
import JumpTiltTraceOrder

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape LPP.Stationary LPP.Profile LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- Finite rectangular weights are the actual original iid array
restricted to reflected sites; the choice of tilt field is irrelevant. -/
def actualRect (N : ℕ) (ω : Environment) : Site N→ℝᵒᵈ :=
  fun v=>OrderDual.toDual (ω (reversedSite v))

theorem actualRect_eq (N : ℕ) (ω : Environment) (B : BusemannField) :
    actualRect N ω=fromStationary N (actualTiltState B ω) := rfl

theorem actualRect_weight (N : ℕ) (ω : Environment) (t x : ℕ) (ht : t≤N) (hx : x≤N) :
    rectWeight (actualRect N ω) t x=ω (-(LPP.site x t)) := by
  unfold rectWeight actualRect
  change ω (reversedSite (time N t,time N x))=ω (-(LPP.site x t))
  congr 1
  apply Prod.ext <;> simp [reversedSite,LPP.site,time_val ht,time_val hx] <;> ring

def actualWindowInput (F : ℤ→Row) (d : ℝ) (i : ℕ) (x : ℕ) : ℝ :=
  F 0 x-F 0 i-d*((x:ℝ)-i)

/-- Exact finite Bellman value in the whole backward cone, for any
tilt profile but centered at the common reference slope d. -/
theorem actual_window_layer_value (N : ℕ) (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1)))
    (b d : ℝ) (i : ℕ) :
    ∀ (n x : ℕ),n≤x→x≤N→
      layerValue (actualWindowInput F d i) (rectWeight (actualRect N ω)) b d n x=
        F n x-F 0 i-d*((x:ℝ)-i)-b*n := by
  intro n
  induction n with
  | zero=>intro x hx hxN;simp [layerValue,actualWindowInput]
  | succ n ih=>
    intro x hx hxN
    have hx0 : x≠0 := by omega
    rw [layerValue,if_neg hx0,ih x (by omega) hxN,ih (x-1) (by omega) (by omega),
      actualRect_weight _ _ _ _ (by omega) hxN]
    have hZ : F (n+1:ℕ) x=ω (-(LPP.site x (n+1:ℕ)))+max (F n (x-1)) (F n x) := by
      rw [hF]
      simp only [update,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    have hxi : ((x-1:ℕ):ℤ)=(x:ℤ)-1 := by omega
    have hxr : ((x-1:ℕ):ℝ)=(x:ℝ)-1 := by exact_mod_cast hxi
    rw [hZ,hxi,hxr]
    push_cast
    rw [show F n ((x:ℤ)-1)-F 0 i-d*((x:ℝ)-1-i)-b*n-d=
      F n ((x:ℤ)-1)-(F 0 i+d*((x:ℝ)-i)+b*n) by ring,
      show F n x-F 0 i-d*((x:ℝ)-i)-b*n=F n x-(F 0 i+d*((x:ℝ)-i)+b*n) by ring,
      max_sub_sub_right,max_comm (F n x)]
    ring

theorem actual_window_parent (N : ℕ) (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1)))
    (b d : ℝ) (i t x : ℕ) (htx : t+1≤x) (hxN : x≤N) :
    (winnerParent (actualWindowInput F d i) (actualRect N ω) b d t x:ℤ)=rowParent (F t) x := by
  unfold winnerParent layerParent rowParent
  rw [actual_window_layer_value N ω F hF b d i t (x-1) (by omega) (by omega),
      actual_window_layer_value N ω F hF b d i t x (by omega) hxN]
  have hxi : ((x-1:ℕ):ℤ)=(x:ℤ)-1 := by omega
  have hxr : ((x-1:ℕ):ℝ)=(x:ℝ)-1 := by exact_mod_cast hxi
  have hcmp : F t ((x-1:ℕ):ℤ)-F 0 i-d*(((x-1:ℕ):ℝ)-i)-b*t-d<
    F t x-F 0 i-d*((x:ℝ)-i)-b*t ↔ F t ((x:ℤ)-1)<F t x := by
    rw [hxi,hxr]
    constructor <;> intro h <;> linarith
  by_cases H : F t ((x:ℤ)-1)<F t x
  · have h' := hcmp.mpr H
    simp only [if_pos H,if_pos (Or.inr h')]
  · have h' := fun h=>H (hcmp.mp h)
    have hno : ¬(x=0 ∨ F t ((x-1:ℕ):ℤ)-F 0 i-d*(((x-1:ℕ):ℝ)-i)-b*t-d<
      F t x-F 0 i-d*((x:ℝ)-i)-b*t) := by
      rintro (h|h)
      · omega
      · exact h' h
    rw [if_neg H,if_neg hno]
    exact hxi

#print axioms actual_window_layer_value
#print axioms actual_window_parent
end KpzJumpAudit.FiniteLPP
