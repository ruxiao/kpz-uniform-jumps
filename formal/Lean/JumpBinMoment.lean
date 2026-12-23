import JumpStripExponential
import JumpExpMoment
import JumpKernel

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Exponential transition weight; an empty maximum has weight zero,
not an artificial finite score. -/
def binWeight (N : ℕ) (P : Segment N → Prop) (b d θ A : ℝ)
    (ω : Site N → ℝᵒᵈ) : ℝ := by
  classical
  exact (Finset.univ : Finset (Option (Segment N))).sup' ⟨none,Finset.mem_univ _⟩
    (fun a => match a with
      | none => 0
      | some a => if P a then Real.exp (θ*(Seg.score a ω b d/A)) else 0)

def binEnvelope (N : ℕ) (P : Segment N → Prop) (b d A κ W c : ℝ)
    (ω : Site N → ℝᵒᵈ) : ℝ := by
  classical
  exact (Finset.univ : Finset (Option (Segment N))).sup' ⟨none,Finset.mem_univ _⟩
    (fun a => match a with
      | none => 0
      | some a => if P a then Seg.score a ω b d/A+κ*|(Seg.disp a:ℝ)-c|/W else 0)

theorem binEnvelope_measurable (N : ℕ) (P : Segment N → Prop) (b d A κ W c : ℝ) :
    Measurable (binEnvelope N P b d A κ W c) := by
  classical
  unfold binEnvelope
  let F (a : Option (Segment N)) (ω : Site N → ℝᵒᵈ) := match a with
    | none => 0
    | some a => if P a then Seg.score a ω b d/A+κ*|(Seg.disp a:ℝ)-c|/W else 0
  have hm : ∀ a, Measurable (F a) := by
    intro a
    cases a with
    | none => exact measurable_const
    | some a =>
      by_cases h : P a
      · simp only [F,if_pos h]
        exact ((Seg.score_measurable a b d).div_const A).add_const _
      · simp only [F,if_neg h]; exact measurable_const
  convert Finset.measurable_sup' (s := (Finset.univ : Finset (Option (Segment N))))
    ⟨none,Finset.mem_univ _⟩ (fun a _ => hm a) using 1
  funext x
  exact (Finset.sup'_apply (⟨none,Finset.mem_univ _⟩ : (Finset.univ : Finset (Option (Segment N))).Nonempty) F x).symm

theorem binWeight_measurable (N : ℕ) (P : Segment N → Prop) (b d θ A : ℝ) :
    Measurable (binWeight N P b d θ A) := by
  classical
  unfold binWeight
  let F (a : Option (Segment N)) (ω : Site N → ℝᵒᵈ) := match a with
    | none => 0
    | some a => if P a then Real.exp (θ*(Seg.score a ω b d/A)) else 0
  have hm : ∀ a, Measurable (F a) := by
    intro a
    cases a with
    | none => exact measurable_const
    | some a =>
      by_cases h : P a
      · simp only [F,if_pos h]
        exact (measurable_const.mul ((Seg.score_measurable a b d).div_const A)).exp
      · simp only [F,if_neg h]; exact measurable_const
  convert Finset.measurable_sup' (s := (Finset.univ : Finset (Option (Segment N))))
    ⟨none,Finset.mem_univ _⟩ (fun a _ => hm a) using 1
  funext x
  exact (Finset.sup'_apply (⟨none,Finset.mem_univ _⟩ : (Finset.univ : Finset (Option (Segment N))).Nonempty) F x).symm

theorem binWeight_nonneg (N : ℕ) (P : Segment N → Prop) (b d θ A : ℝ)
    (ω : Site N → ℝᵒᵈ) : 0≤binWeight N P b d θ A ω := by
  classical
  unfold binWeight
  exact Finset.le_sup' (s := (Finset.univ : Finset (Option (Segment N))))
    (fun a => match a with | none => (0:ℝ) | some a => if P a then Real.exp (θ*(Seg.score a ω b d/A)) else 0)
    (Finset.mem_univ (none : Option (Segment N)))

theorem binEnvelope_ge (N : ℕ) (P : Segment N → Prop) (b d A κ W c : ℝ)
    (ω : Site N → ℝᵒᵈ) (a : Segment N) (ha : P a) :
    Seg.score a ω b d/A+κ*|(Seg.disp a:ℝ)-c|/W≤binEnvelope N P b d A κ W c ω := by
  classical
  unfold binEnvelope
  have H := Finset.le_sup' (s := (Finset.univ : Finset (Option (Segment N))))
    (fun a => match a with | none => 0 | some a => if P a then Seg.score a ω b d/A+κ*|(Seg.disp a:ℝ)-c|/W else 0)
    (Finset.mem_univ (some a))
  simpa only [if_pos ha] using H

theorem binEnvelope_tail_subset (N T : ℕ) (μ : Measure ℝᵒᵈ) (b d K κ x0 z : ℝ)
    (hz : 0≤z) (hT : 0<T) (P : Segment N → Prop)
    (hP : ∀ a,P a → Seg.startTime a=0 ∧ Seg.len a=T ∧
      x0≤(Seg.startPos a:ℝ) ∧ (Seg.startPos a:ℝ)≤x0+timeWidth T μ b d K) :
    {ω | z<binEnvelope N P b d (timeScale T μ b d) κ (timeWidth T μ b d K) (preferredPos T μ b d) ω} ⊆
      normalizedStartStrip N T μ b d K κ x0 z := by
  classical
  intro ω hω
  let A := timeScale T μ b d
  let W := timeWidth T μ b d K
  let c : ℝ := preferredPos T μ b d
  let v := c/T
  let F (a : Option (Segment N)) := match a with
    | none => 0
    | some a => if P a then Seg.score a ω b d/A+κ*|(Seg.disp a:ℝ)-c|/W else 0
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup'
    (⟨none,Finset.mem_univ _⟩ : (Finset.univ : Finset (Option (Segment N))).Nonempty) F
  change z<(Finset.univ : Finset (Option (Segment N))).sup' ⟨none,Finset.mem_univ _⟩ F at hω
  rw [ha] at hω
  cases a with
  | none => exact (not_lt_of_ge hz hω).elim
  | some a =>
    by_cases hPa : P a
    · obtain ⟨ht,hl,hlo,hhi⟩ := hP a hPa
      obtain ⟨p,hp⟩ := endpointScore_attained ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d
      have hs : Seg.score a ω b d=prefixScore (Seg.env a ω) b d p (Seg.len a) := hp
      have hv0 : Seg.pathMoving a p v 0=(Seg.startPos a:ℝ) := by
        unfold Seg.pathMoving
        simp [vertex,time,p.property.1,ht]
      have hvT : Seg.pathMoving a p v (Seg.len a)-Seg.pathMoving a p v 0=(Seg.disp a:ℝ)-c := by
        have ee := vertex_after_end p (Seg.len a) le_rfl
        have he : (vertex p (Seg.len a)).2.val=Seg.disp a := by rw [ee]
        rw [hv0]
        unfold Seg.pathMoving
        rw [he,ht,hl]
        simp only [Nat.cast_zero,zero_add]
        have hT' : (T:ℝ)≠0 := by exact_mod_cast hT.ne'
        unfold v
        field_simp
        ring
      refine ⟨a,p,Seg.len a,0,le_rfl,Nat.zero_le _,by unfold Seg.endTime;omega,?_,?_,?_⟩
      · change x0≤Seg.pathMoving a p v 0; rw [hv0]; exact hlo
      · change Seg.pathMoving a p v 0≤x0+W; rw [hv0]; exact hhi
      change z<(prefixScore (Seg.env a ω) b d p (Seg.len a)-prefixScore (Seg.env a ω) b d p 0)/A+
        κ*|Seg.pathMoving a p v (Seg.len a)-Seg.pathMoving a p v 0|/W
      rw [prefix_zero,sub_zero,hvT,←hs]
      simpa [F,hPa] using hω
    · have : z<0 := by simpa [F,hPa] using hω
      linarith

theorem binWeight_penalty (N : ℕ) (P : Segment N → Prop) (b d θ A κ W c D : ℝ)
    (hθ : 0≤θ) (hκ : 0≤κ) (hW : 0<W)
    (hP : ∀ a,P a → D≤|(Seg.disp a:ℝ)-c|/W)
    (ω : Site N → ℝᵒᵈ) :
    binWeight N P b d θ A ω ≤
      Real.exp (θ*binEnvelope N P b d A κ W c ω)*Real.exp (-θ*κ*D) := by
  classical
  unfold binWeight
  apply Finset.sup'_le
  intro a _
  cases a with
  | none => positivity
  | some a =>
    by_cases ha : P a
    · simp only [if_pos ha]
      rw [←Real.exp_add,Real.exp_le_exp]
      have he := binEnvelope_ge N P b d A κ W c ω a ha
      have hp := mul_le_mul_of_nonneg_left (hP a ha) hκ
      have hr : Seg.score a ω b d/A≤binEnvelope N P b d A κ W c ω-κ*D := by
        rw [←mul_div_assoc] at hp
        linarith only [he,hp]
      nlinarith only [mul_le_mul_of_nonneg_left hr hθ]
    · simp only [if_neg ha]; positivity

#print axioms binEnvelope_tail_subset
#print axioms binWeight_penalty
end KpzJumpAudit.FiniteLPP
