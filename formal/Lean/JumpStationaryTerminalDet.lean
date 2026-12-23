import JumpStationaryInputBarrier
import JumpTerminalConfinementDet

noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Reflected site in time-position coordinates before truncation to
a finite antidiagonal square. -/
def reflectedAt (t i : ℕ) : LPP.Site := (-(i:ℤ),(i:ℤ)-(t:ℤ))

theorem reflectedAt_diff (t i j : ℕ) :
    reflectedAt t j=reflectedAt t i+((i:ℤ)-(j:ℤ)) • ((1:ℤ),(-1:ℤ)) := by
  apply Prod.ext <;> simp [reflectedAt,Prod.smul_mk,smul_eq_mul] <;> ring

/-- The centered input height at the start of an actual segment,
relative to the preferred start for its prescribed end. -/
def stationaryInput {N : ℕ} (p q : ℝ) (a : Segment N) (i₀ : ℕ) (s : State) :=
  centered p q (reflectedAt (Seg.startTime a) (Seg.startPos a))
    (reflectedAt (Seg.startTime a) i₀) s

theorem stationaryInput_barrier {N : ℕ} (p q ε A z : ℝ) (W : ℕ) (a : Segment N)
    (i₀ c : ℕ) (s : State) (hc : i₀+c=Seg.endPos a)
    (hgood : s ∉ directionalBarrierEvent p q (reflectedAt (Seg.startTime a) i₀) (1,-1) W A ε z) :
    |stationaryInput p q a i₀ s|/A≤z+ε*|(Seg.disp a:ℝ)-c|/W := by
  let r := (i₀:ℤ)-(Seg.startPos a:ℤ)
  have H : |centered p q (reflectedAt (Seg.startTime a) i₀)
      (reflectedAt (Seg.startTime a) i₀+r • ((1:ℤ),(-1:ℤ))) s|/A-
      ε*|(r:ℝ)|/W≤z := by
    by_contra! hh
    exact hgood ⟨r,hh⟩
  rw [←reflectedAt_diff (Seg.startTime a) i₀ (Seg.startPos a)] at H
  have hD : (r:ℝ)=(Seg.disp a:ℝ)-c := by
    have H : i₀+c=Seg.startPos a+Seg.disp a := hc
    unfold r
    push_cast
    exact_mod_cast (show (i₀:ℤ)-(Seg.startPos a:ℤ)=(Seg.disp a:ℤ)-c by omega)
  rw [hD] at H
  unfold stationaryInput
  rw [centered_swap p q s (reflectedAt (Seg.startTime a) i₀) (reflectedAt (Seg.startTime a) (Seg.startPos a)),abs_neg]
  linarith only [H]

/-- §14.2's pointwise penalized bound in the actual stationary iid
environment, with the input chosen from the very same state. -/
theorem stationary_terminal_penalized {N : ℕ} (T h : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (p q K κ x0 z : ℝ) (hK : 3≤K) (hκ : 0<κ) (hz : 0≤z) (hT : 0<T)
    (s : State) (a : Segment N) (i₀ : ℕ)
    (P : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (ha : Seg.len a=h) (ht : Seg.endTime a≤ T)
    (hc : i₀+preferredPos h μ q (p-q)=Seg.endPos a)
    (hstrip : fromStationary N s ∉ normalizedTerminalStrip N T μ q (p-q) K κ x0 z)
    (hbar : s ∉ directionalBarrierEvent p q (reflectedAt (Seg.startTime a) i₀) (1,-1)
      (timeWidth T μ q (p-q) K) (timeScale T μ q (p-q)) (κ/4) z)
    (hw : let v := (preferredPos T μ q (p-q):ℝ)/T
      x0≤Seg.pathMoving a P v (Seg.len a) ∧
        Seg.pathMoving a P v (Seg.len a)≤x0+timeWidth T μ q (p-q) K)
    (i j : ℕ) (hi : i≤Seg.len a) (hj : j≤Seg.len a) :
    let v := (preferredPos T μ q (p-q):ℝ)/T
    let A := timeScale T μ q (p-q)
    let W := timeWidth T μ q (p-q) K
    (prefixScore (Seg.env a (fromStationary N s)) q (p-q) P (Seg.len a)+
      stationaryInput p q a i₀ s)/A+
        (κ/2)*|Seg.pathMoving a P v i-Seg.pathMoving a P v j|/W≤2*z+κ/2 := by
  exact terminal_path_penalized T h μ hμ q (p-q) K κ x0 z hK hκ hz hT
    (fromStationary N s) hstrip a P ha ht hw (stationaryInput p q a i₀ s)
    (stationaryInput_barrier p q (κ/4) (timeScale T μ q (p-q)) z
      (timeWidth T μ q (p-q) K) a i₀ _ s hc hbar) i j hi hj

#print axioms stationaryInput_barrier
#print axioms stationary_terminal_penalized
end KpzJumpAudit.FiniteLPP
