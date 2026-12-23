import JumpTubeIndependentDyadic
import JumpTubeAgeTail

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- Restrict the all-interval tail to a cell. The finite subtype is
allowed to be empty, so no condition on the representative of an
empty cell is used. -/
theorem uniform_tube_cell_tail {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)
    (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ C γ δ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < δ ∧
    ∀ {c : ℝ}, c ≤ δ → ∀ m : ℕ, 2 ≤ m →
    ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) → (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    ∀ L : ℕ, ∀ G : TubeDyadicGroups c m L lo hi, ∀ t i, ∀ l : ℕ, 0 < l →
    (LPP.iid LPP.uniformWeights).real {ω | (l:ℝ)^20 <
      (((G.S t i).filter fun j => ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)).card : ℝ)} ≤
      C * Real.exp (-γ * Real.sqrt l) := by
  obtain ⟨C, γ, δ, hC, hγ, hδ, htail⟩ := uniform_tube_age_tail f hab hBm
  refine ⟨C, γ, δ, hC, hγ, hδ, ?_⟩
  intro c hc m hm J _ lo hi hord hdis L G t i l hl
  let s := G.S t i
  let d := G.d t i
  have hnear (j : ↥s) :
      |(lo j:ℝ) - d| ≤ δ / tubeA d m ∧ |(hi j:ℝ) - d| ≤ δ / tubeA d m := by
    have hm' := div_le_div_of_nonneg_right hc (tubeA_pos d m).le
    obtain ⟨h₁, h₂⟩ := G.near t i j j.property
    exact ⟨h₁.trans hm', h₂.trans hm'⟩
  refine le_trans (measureReal_mono ?_) (htail m hm d
    (fun j : ↥s => lo j) (fun j : ↥s => hi j) (fun j => hord j)
    (fun j k h => hdis j k fun e => h (Subtype.ext e)) hnear l hl)
  intro ω hω
  let P := fun j => ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)
  change (l:ℝ)^20 < ((s.filter P).card : ℝ) at hω
  change l^20 ≤ (Finset.univ.filter fun j : ↥s => P j.val).card
  rw [Finset.univ_eq_attach s, Finset.filter_attach P, Finset.card_map, Finset.card_attach]
  exact_mod_cast hω.le

#print axioms uniform_tube_cell_tail
end KpzJumpAudit.FiniteLPP
