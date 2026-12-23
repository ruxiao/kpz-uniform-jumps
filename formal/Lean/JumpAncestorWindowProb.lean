import JumpAncestorWindowDet
import JumpStationaryOutputTail
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Directional
namespace KpzJumpAudit.FiniteLPP

variable {Ω : Type*} [MeasurableSpace Ω]

def ancestorWindowBound {N T i : ℕ} (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) (b d K κ z : ℝ)
    (hpad : i+preferredPos T μ b d+timeWidth T μ b d K+T≤N)
    (ω : Site N→ℝᵒᵈ) (Z : ℕ→ℝ) : Prop :=
  let c := preferredPos T μ b d
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  let v := (c:ℝ)/T
  ∀ (x : ℕ) (hx₁ : i+c≤ x) (hx₂ : x≤ i+c+W),
    let a := winnerSegment Z ω b d T x hTN (by omega)
    let P := winnerPath Z ω b d T x hTN (by omega)
    let C := 8+κ
    let R := 2*(C+2)*z/κ+1/2
    (∀ j k : ℕ,j≤T→k≤T→ |Seg.pathMoving a P v j-Seg.pathMoving a P v k|≤R*W) ∧
    |prefixScore (Seg.env a ω) b d P T|/A≤C*z+z+(κ/4)*(R+1)

def ancestorPreferredBad (N T i : ℕ) (μ : Measure ℝᵒᵈ) (b d z : ℝ)
    (hTN : T≤N) (hi : i+T≤N) : Set State :=
  {s | Seg.score (Seg.make N 0 i T (preferredPos T μ b d) (by omega) hi (preferredPos_le T μ b d))
      (fromStationary N s) b d≤-z*timeScale T μ b d}

/-- Join actual stationary weights to an independent arbitrary input.
The pointwise proof on their product law gives a simultaneous tail
bound without a union bound over the W terminal sites. -/
theorem ancestor_window_product_bound {N T i : ℕ} (hT : 0<T) (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) (p q K κ z : ℝ) (hκ : 0<κ) (hz : 1≤z)
    (hW : 0<timeWidth T μ q (p-q) K)
    (hi : T≤ i+preferredPos T μ q (p-q))
    (hpad : i+preferredPos T μ q (p-q)+timeWidth T μ q (p-q) K+T≤N)
    (ν : ProbabilityMeasure State) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (X : ℤ→Ω→ℝ) (hupdate : ∀ᵐ s ∂(ν:Measure State),∀ x,Update x s) :
    let A := timeScale T μ q (p-q)
    let W := timeWidth T μ q (p-q) K
    let c := preferredPos T μ q (p-q)
    let E : Set State := {s | fromStationary N s∈normalizedTerminalStrip N T μ q (p-q) K κ i z}
    let F := directionalBarrierEvent p q (reflectedAt 0 i) (1,-1) W A (κ/4) z
    let H := ancestorPreferredBad N T i μ q (p-q) z hTN (by omega)
    let O : Set State := {s | z*A < centeredMax p q (reflectedAt T (i+c)) (1,-1) W s}
    let G := generalInputBarrier X i W A (κ/4) z
    ((ν:Measure State).prod ρ).real {v | ¬ancestorWindowBound hTN μ q (p-q) K κ z hpad
      (fromStationary N v.1) (fun x => X x v.2-X i v.2)}≤
      (ν:Measure State).real E+(ν:Measure State).real F+(ν:Measure State).real H+
      (ν:Measure State).real O+ρ.real G := by
  dsimp only
  let A := timeScale T μ q (p-q)
  let W := timeWidth T μ q (p-q) K
  let c := preferredPos T μ q (p-q)
  let E : Set State := {s | fromStationary N s∈normalizedTerminalStrip N T μ q (p-q) K κ i z}
  let F := directionalBarrierEvent p q (reflectedAt 0 i) (1,-1) W A (κ/4) z
  let H := ancestorPreferredBad N T i μ q (p-q) z hTN (by omega)
  let O : Set State := {s | z*A < centeredMax p q (reflectedAt T (i+c)) (1,-1) W s}
  let G := generalInputBarrier X i W A (κ/4) z
  let R : Set State := {s | ¬∀ x,Update x s}
  let badS := E∪F∪H∪O∪R
  let P := (ν:Measure State).prod ρ
  let bad : Set (State×Ω) := {v | ¬ancestorWindowBound hTN μ q (p-q) K κ z hpad
    (fromStationary N v.1) (fun x => X x v.2-X i v.2)}
  have hR : (ν:Measure State).real R=0 := by
    have hr : (ν:Measure State) R=0 := ae_iff.mp hupdate
    rw [measureReal_def,hr,ENNReal.toReal_zero]
  have hin : bad⊆(badS ×ˢ (univ : Set Ω))∪((univ : Set State) ×ˢ G) := by
    rintro ⟨s,θ⟩ hb
    by_contra! hh
    have hnot : s∉badS ∧ θ∉G := by simpa using hh
    have hE : s∉E := fun H=>hnot.1 (Or.inl (Or.inl (Or.inl (Or.inl H))))
    have hF : s∉F := fun H=>hnot.1 (Or.inl (Or.inl (Or.inl (Or.inr H))))
    have hH : s∉H := fun H=>hnot.1 (Or.inl (Or.inl (Or.inr H)))
    have hO : s∉O := fun H=>hnot.1 (Or.inl (Or.inr H))
    have hU : ∀ x,Update x s := by
      by_contra H
      exact hnot.1 (Or.inr H)
    let Z := fun x : ℕ=>X x θ-X i θ
    have hZ : ∀ x : ℕ, |Z x|/A≤z+(κ/4)*|(x:ℝ)-i|/W := by
      intro x
      by_contra! hbad
      apply hnot.2
      refine ⟨(x:ℤ),?_⟩
      push_cast
      change z < |Z x|/A-(κ/4)*|(x:ℝ)-i|/W
      linarith
    have hpre : let a := Seg.make N 0 i T c (by omega) (by omega) (preferredPos_le T μ q (p-q));
        -z*A≤Seg.score a (fromStationary N s) q (p-q) := by
      exact (lt_of_not_ge hH).le
    have hosc : centeredMax p q (reflectedAt T (i+c)) (1,-1) W s≤z*A := le_of_not_gt hO
    exact hb (ancestor_window_good hT hTN μ p q K κ z hκ hz hW hi hpad s hU Z hE hF hZ hpre hosc)
  have hstate : (ν:Measure State).real badS≤
      (ν:Measure State).real E+(ν:Measure State).real F+(ν:Measure State).real H+(ν:Measure State).real O := by
    unfold badS
    have h1 := measureReal_union_le (μ:=(ν:Measure State)) (E∪F∪H∪O) R
    have h2 := measureReal_union_le (μ:=(ν:Measure State)) (E∪F∪H) O
    have h3 := measureReal_union_le (μ:=(ν:Measure State)) (E∪F) H
    have h4 := measureReal_union_le (μ:=(ν:Measure State)) E F
    linarith only [h1,h2,h3,h4,hR]
  change P.real bad≤(ν:Measure State).real E+(ν:Measure State).real F+(ν:Measure State).real H+
      (ν:Measure State).real O+ρ.real G
  refine (measureReal_mono (μ:=P) hin).trans ((measureReal_union_le _ _).trans ?_)
  unfold P
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,mul_one,one_mul]
  linarith only [hstate]

#print axioms ancestor_window_product_bound
end KpzJumpAudit.FiniteLPP
