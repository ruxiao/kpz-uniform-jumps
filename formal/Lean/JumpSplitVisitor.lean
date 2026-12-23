import JumpVisitLinearTail
import JumpVisitorTraceCount
import JumpPackingCorridorUpper

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {ι : Type*} {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j))

/-- A full visit controls the corridor. On a shorter slab we test
only the terminal, in one of a deterministic list of windows. -/
def splitVisitorBad (T n u i l L Y W : ℕ) (b d v A₀ A R S : ℝ) : Set Environment :=
  visitorTraceBad slope f T T v i (i+Y) b d A₀ (R*l*Y) (S*l) ∪
    ⋃ j : Fin (2*(L*l)),
      let x := (i:ℝ) - (L*l)*W + j.val*W
      visitorTraceBad slope f (↑(u+n:ℕ)) n v x (x+W) b d A (R*l*W) (S*l)

theorem splitVisitorBad_prob (T n u i l L Y W : ℕ) (b d v A₀ A R S γ C : ℝ)
    (hl : 0 < l) (hγ : 0 < γ) (hC : 0 < C)
    (h₁ : VisitTail slope f T b d v Y A₀ γ C R S)
    (h₂ : VisitTail slope f n b d v W A γ C R S) :
    (LPP.iid LPP.uniformWeights).real (splitVisitorBad slope f T n u i l L Y W b d v A₀ A R S)
      ≤ ((1+2*L)*C*(8/γ^2))*exp (-(γ/2)*√l) := by
  let B := C*exp (-γ*√l)
  let P := LPP.iid LPP.uniformWeights
  let E := fun j : Fin (2*(L*l)) =>
    let x := (i:ℝ) - (L*l)*W + j.val*W
    visitorTraceBad slope f (↑(u+n:ℕ)) n v x (x+W) b d A (R*l*W) (S*l)
  have hsum : P.real (⋃ j, E j) ≤ (2:ℝ)*(L*l)*B := by
    refine (measureReal_iUnion_fintype_le E).trans ?_
    calc
      ∑ j, P.real (E j) ≤ ∑ _ : Fin (2*(L*l)), B :=
        Finset.sum_le_sum fun j _ => h₂ _ _ l hl
      _ = _ := by simp
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  refine (measureReal_union_le _ _).trans ((add_le_add (h₁ T i l hl) hsum).trans ?_)
  calc
    B + 2*(L*l)*B ≤ (1+2*L)*C*((l:ℝ)*exp (-γ*√l)) := by
      have hB : 0 ≤ B := by unfold B; positivity
      dsimp only [B]
      linarith only [show C * exp (-γ*√l) * 1 ≤ C * exp (-γ*√l) * l from
        mul_le_mul_of_nonneg_left hl' hB]
    _ ≤ _ := by
      rw [mul_assoc ((1+2*L)*C)]
      exact mul_le_mul_of_nonneg_left (visitor_tail_absorb γ l hγ hl') (by positivity)

theorem splitVisitorGood (T n u i l L Y W : ℕ) (b d v A₀ A R S : ℝ)
    (hu : u+n ≤ T) (hl : 0 < l) (hL : 0 < L) (hW : 0 < W) (hA : 0 < A)
    (hsize : (R+1)*Y ≤ (L:ℝ)*W) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ω ∉ splitVisitorBad slope f T n u i l L Y W b d v A₀ A R S →
    ∀ (j : ι) (x : ℤ),
      let F := fun t => (f j).profile t ω
      let p := forwardTrace F T x
      traceVisits T v i (i+Y) p →
        -S*l*A ≤ actualTraceScore ω F b d n (↑(u+n:ℕ)) (p (u+n)) ∧
        ∀ t ≤ n, (i:ℝ)-(L*l)*W ≤ (p (u+t):ℝ) - v*((u:ℝ)+t) ∧
          (p (u+t):ℝ) - v*((u:ℝ)+t) ≤ (i:ℝ)+((L*l:ℕ)+1)*W := by
  apply Filter.Eventually.of_forall
  intro ω hgood j x F p hv
  obtain ⟨w,hw,hw₁,hw₂⟩ := hv
  have hd : ∀ a c : ℕ, a ≤ T → c ≤ T →
      |((p a:ℝ)-v*a) - ((p c:ℝ)-v*c)| ≤ R*l*Y := by
    by_contra h
    apply hgood
    refine Or.inl ⟨j,x,⟨T-w,by omega,?_⟩,fun H => h H.1⟩
    have he : (((T:ℤ):ℝ) - ((T-w:ℕ):ℝ)) = w := by
      rw [Nat.cast_sub hw]
      push_cast
      ring
    rw [he]
    exact ⟨hw₁,hw₂⟩
  let z := (i:ℝ)-(L:ℝ)*l*W
  have hsize' : R*l*Y+Y ≤ (L:ℝ)*l*W := by
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith only [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α:=ℝ) l),
      mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) Y)]
  have hb (t : ℕ) (ht : t ≤ T) :
      z ≤ (p t:ℝ)-v*t ∧ (p t:ℝ)-v*t ≤ (i:ℝ)+(L:ℝ)*l*W := by
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp (hd t w ht hw)
    unfold z
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) Y]
  constructor
  · let y := (p (u+n):ℝ)-v*(↑(u+n:ℕ):ℝ)
    obtain ⟨hs,he⟩ := hb (u+n) hu
    obtain ⟨q,hq,hq'⟩ := real_window_cover z y W (2*(L*l)) (by positivity)
       (by positivity) hs (by
         unfold z
         push_cast
         convert he using 1
         ring)
    by_contra h
    apply hgood
    apply Or.inr
    refine mem_iUnion.mpr ⟨q, j, p (u+n), ⟨0, Nat.zero_le _, ?_⟩, ?_⟩
    · simp only [backTrace, Nat.cast_zero, sub_zero]
      unfold z y at hq hq'
      push_cast at hq hq' ⊢
      constructor <;> linarith only [hq,hq']
    · intro H
      have hs' := (abs_le.mp ((div_le_iff₀ hA).mp H.2)).1
      apply h
      rw [neg_mul,neg_mul]
      exact hs'
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hb (u+t) (by omega)
    unfold z at h₁
    push_cast at h₁ h₂ ⊢
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) W]

#print axioms splitVisitorBad_prob
#print axioms splitVisitorGood
end KpzJumpAudit.FiniteLPP
