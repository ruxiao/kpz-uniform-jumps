import JumpAncestorMeasurableActual
import JumpAncestorWindowProb

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The simultaneous winner-score and diameter event is measurable in
the actual array and arbitrary measurable initial process. -/
theorem ancestorWindowBound_measurable {N T i : ℕ} (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) (b d K κ z : ℝ)
    (hpad : i+preferredPos T μ b d+timeWidth T μ b d K+T≤N)
    (ω : Ω→Site N→ℝᵒᵈ) (Z : Ω→ℕ→ℝ)
    (hω : ∀ v,Measurable (fun s=>ω s v)) (hZ : ∀ x,Measurable (fun s=>Z s x)) :
    MeasurableSet {s | ancestorWindowBound hTN μ b d K κ z hpad (ω s) (Z s)} := by
  let c := preferredPos T μ b d
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  let v := (c:ℝ)/T
  let C := 8+κ
  let R := 2*(C+2)*z/κ+1/2
  let E (x : ℕ) (hx₁ : i+c ≤ x) (hx₂ : x ≤ i+c+W) :=
    {s | (∀ j k : ℕ,j≤T→k≤T→
      |Seg.pathMoving (winnerSegment (Z s) (ω s) b d T x hTN (by omega))
        (winnerPath (Z s) (ω s) b d T x hTN (by omega)) v j -
       Seg.pathMoving (winnerSegment (Z s) (ω s) b d T x hTN (by omega))
        (winnerPath (Z s) (ω s) b d T x hTN (by omega)) v k|≤R*W) ∧
      |prefixScore (Seg.env (winnerSegment (Z s) (ω s) b d T x hTN (by omega)) (ω s)) b d
        (winnerPath (Z s) (ω s) b d T x hTN (by omega)) T|/A≤C*z+z+(κ/4)*(R+1)}
  have hE (x : ℕ) (hx₁ : i+c ≤ x) (hx₂ : x ≤ i+c+W) : MeasurableSet (E x hx₁ hx₂) := by
    let F (j : ℕ) := fun s=>(winningPosition (winnerParent (Z s) (ω s) b d) T x j:ℝ)-v*j
    have hF (j : ℕ) : Measurable (F j) :=
      (measurable_of_countable (fun n : ℕ=>(n:ℝ))).comp
        (winnerPosition_measurable Z ω b d hZ hω T x j) |>.sub measurable_const
    have hD : MeasurableSet {s | ∀ j k : ℕ,j≤T→k≤T→ |F j s-F k s|≤R*W} := by
      simp only [Set.setOf_forall]
      apply MeasurableSet.iInter
      intro j
      apply MeasurableSet.iInter
      intro k
      apply MeasurableSet.iInter
      intro hj
      apply MeasurableSet.iInter
      intro hk
      exact measurableSet_le (continuous_abs.measurable.comp ((hF j).sub (hF k))) measurable_const
    have hS : MeasurableSet {s | |prefixScore
      (Seg.env (winnerSegment (Z s) (ω s) b d T x hTN (by omega)) (ω s)) b d
        (winnerPath (Z s) (ω s) b d T x hTN (by omega)) T|/A≤C*z+z+(κ/4)*(R+1)} :=
      measurableSet_le ((continuous_abs.measurable.comp (winnerScore_measurable Z ω b d hZ hω T x hTN (by omega))).div_const A)
        measurable_const
    have he : E x hx₁ hx₂ = {s | ∀ j k : ℕ,j≤T→k≤T→ |F j s-F k s|≤R*W} ∩
        {s | |prefixScore (Seg.env (winnerSegment (Z s) (ω s) b d T x hTN (by omega)) (ω s)) b d
        (winnerPath (Z s) (ω s) b d T x hTN (by omega)) T|/A≤C*z+z+(κ/4)*(R+1)} := by
      ext s
      simp only [E,mem_inter_iff,mem_setOf_eq]
      apply and_congr_left'
      constructor <;> intro h j k hj hk <;>
        simpa only [F,winnerMoving_eq _ _ _ _ _ _ _ _ _ _ hj,winnerMoving_eq _ _ _ _ _ _ _ _ _ _ hk] using h j k hj hk
    rw [he]
    exact hD.inter hS
  have he : {s | ancestorWindowBound hTN μ b d K κ z hpad (ω s) (Z s)} =
      ⋂ x : ℕ, ⋂ hx₁ : i+c ≤ x, ⋂ hx₂ : x ≤ i+c+W, E x hx₁ hx₂ := by
    ext s
    simp [ancestorWindowBound,E,c,W,A,v,C,R]
  rw [he]
  exact MeasurableSet.iInter fun x=>MeasurableSet.iInter fun h₁=>MeasurableSet.iInter fun h₂=>hE x h₁ h₂

#print axioms ancestorWindowBound_measurable
end KpzJumpAudit.FiniteLPP
