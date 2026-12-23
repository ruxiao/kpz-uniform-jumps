import JumpRightLimit
import JumpGridChangeCount

noncomputable section
open Classical MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KpzJumpAudit

def jumpPoints (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x ∈ Icc a b | ¬ContinuousAt f x}

/-- A right-continuous step path with finitely many jumps on each bounded
interval. This notion also applies to differences of nondecreasing paths. -/
structure LocalJumpStep (f : ℝ → ℝ) : Prop where
  finite : ∀ a b, (f '' Icc a b).Finite
  right : ∀ x, ∀ᶠ y in 𝓝[≥] x, f y = f x
  left : ∀ x, ∃ c, ∀ᶠ y in 𝓝[<] x, f y = c
  jumps : ∀ a b, (jumpPoints f a b).Finite

theorem locally_finite_limit {f : ℝ → ℝ} (hf : ∀ a b, (f '' Icc a b).Finite)
    {x y : ℝ} {s : Set ℝ} (ht : Tendsto f (𝓝[s] x) (𝓝 y)) :
    ∀ᶠ t in 𝓝[s] x, f t = y := by
  let T := f '' Icc (x-1) (x+1)
  have hc : IsClosed (T \ {y}) := (hf _ _).sdiff.isClosed
  have ho : (T \ {y})ᶜ ∈ 𝓝 y := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [ht.eventually ho, mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds (show x-1 < x by linarith) (show x < x+1 by linarith))] with t h₁ h₂
  by_contra h
  exact h₁ ⟨⟨t, h₂, rfl⟩, h⟩

theorem mono_jump_iff {f : ℝ → ℝ} (ho : Monotone f)
    (hr : ∀ x, Function.rightLim f x = f x) (x : ℝ) :
    ¬ContinuousAt f x ↔ Function.leftLim f x < f x := by
  rw [ho.continuousAt_iff_leftLim_eq_rightLim, hr]
  exact (ho.leftLim_le le_rfl).lt_iff_ne.symm

theorem mono_step_of_finite {f : ℝ → ℝ} (ho : Monotone f)
    (hr : ∀ x, Function.rightLim f x = f x)
    (hf : ∀ a b, (f '' Icc a b).Finite) : LocalJumpStep f := by
  refine ⟨hf, fun x => locally_finite_limit hf
    (continuousWithinAt_Ioi_iff_Ici.mp (ho.continuousWithinAt_Ioi_iff_rightLim_eq.mpr (hr x))),
    fun x => ⟨_, locally_finite_limit hf (ho.tendsto_leftLim x)⟩, ?_⟩
  intro a b
  have ht : ∀ {x y}, x < y → y ∈ jumpPoints f a b → f x < f y := by
    intro x y hxy hy
    exact (ho.le_leftLim hxy).trans_lt ((mono_jump_iff ho hr y).mp hy.2)
  refine Set.Finite.of_injOn (f := f) (t := f '' Icc a b) (fun x hx => ⟨x, hx.1, rfl⟩) ?_ (hf a b)
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun h => (ht h hx).ne he.symm)
    (le_of_not_gt fun h => (ht h hy).ne he)

namespace LocalJumpStep
variable {f g : ℝ → ℝ}

theorem right_cont (hf : LocalJumpStep f) (x : ℝ) : ContinuousWithinAt f (Ici x) x :=
  tendsto_const_nhds.congr' ((hf.right x).mono fun _ h => h.symm)

theorem locally_constant (hf : LocalJumpStep f) {x : ℝ} (h : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have ht : Tendsto f (𝓝[Set.univ] x) (𝓝 (f x)) := by simpa using h.tendsto
  simpa using locally_finite_limit hf.finite ht

theorem map₂ (hf : LocalJumpStep f) (hg : LocalJumpStep g) (φ : ℝ → ℝ → ℝ) :
    LocalJumpStep fun x => φ (f x) (g x) := by
  constructor
  · intro a b
    apply ((hf.finite a b).image2 φ (hg.finite a b)).subset
    rintro _ ⟨x, h, rfl⟩
    exact ⟨f x, ⟨x, h, rfl⟩, g x, ⟨x, h, rfl⟩, rfl⟩
  · intro x
    filter_upwards [hf.right x, hg.right x] with y hy hz
    rw [hy, hz]
  · intro x
    obtain ⟨u, hu⟩ := hf.left x
    obtain ⟨v, hv⟩ := hg.left x
    refine ⟨φ u v, ?_⟩
    filter_upwards [hu, hv] with y hy hz
    rw [hy, hz]
  · intro a b
    apply ((hf.jumps a b).union (hg.jumps a b)).subset
    rintro x ⟨hx, h⟩
    by_contra he
    have h₁ : ContinuousAt f x := by_contra fun hn => he (Or.inl ⟨hx, hn⟩)
    have h₂ : ContinuousAt g x := by_contra fun hn => he (Or.inr ⟨hx, hn⟩)
    apply h
    refine (continuousAt_const (y := φ (f x) (g x))).congr_of_eventuallyEq ?_
    filter_upwards [hf.locally_constant h₁, hg.locally_constant h₂] with y hy hz
    rw [hy, hz]

theorem const (c : ℝ) : LocalJumpStep (fun _ => c) := by
  apply mono_step_of_finite monotone_const
  · exact fun _ => monotone_const.continuousWithinAt_Ioi_iff_rightLim_eq.mp continuousWithinAt_const
  · intro a b
    apply (Set.finite_singleton c).subset
    rintro _ ⟨x, _, rfl⟩
    rfl

theorem sub (hf : LocalJumpStep f) (hg : LocalJumpStep g) :
    LocalJumpStep fun x => f x - g x := hf.map₂ hg (· - ·)

theorem add (hf : LocalJumpStep f) (hg : LocalJumpStep g) :
    LocalJumpStep fun x => f x + g x := hf.map₂ hg (· + ·)

/-- The same bound works for every monotone finite mesh, in particular
for all levels of every nested refinement. -/
theorem bounded_changes (hf : LocalJumpStep f) (ho : Monotone f) (a b : ℝ) :
    ∃ K : ℕ, ∀ (n : ℕ) (z : ℕ → Icc a b), Monotone z →
      ((Finset.range n).filter fun j => f (z j) ≠ f (z (j+1))).card ≤ K := by
  refine ⟨(hf.finite a b).toFinset.card, ?_⟩
  intro n z hz
  have hmono : Monotone (fun j => f (z j)) := fun _ _ h => ho (hz h)
  refine le_trans (Nat.le_succ _) ?_
  rw [Nat.succ_eq_add_one, ← grid_change_count _ hmono]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact (hf.finite a b).mem_toFinset.mpr ⟨z j, (z j).2, rfl⟩

#print axioms mono_step_of_finite
#print axioms map₂
#print axioms bounded_changes
end LocalJumpStep
end KpzJumpAudit
