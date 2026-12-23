import JumpTerminalFamily

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

abbrev TerminalPath (h : ℕ) := Σ y : Fin (h+1), Path h y
noncomputable instance (h : ℕ) : Fintype (TerminalPath h) := by classical infer_instance

/-- Read coordinates on a deterministic moving tube based at a fixed
terminal. Only arrival layers are relevant. -/
def terminalTubeSet (N t h j : ℕ) (v R : ℝ) : Set (Site N) :=
  {x | t<x.1.val ∧ x.1.val≤t+h ∧ |(x.2.val:ℝ)-j+v*((t+h:ℕ):ℝ)-v*x.1.val|≤R}

/-- Geometric constraint in local time: translating endpoints changes
neither admissibility nor the centered motion relative to the line. -/
def terminalTubeFits (h : ℕ) (v R : ℝ) (P : TerminalPath h) : Prop :=
  ∀ k : ℕ,k≤ h → |((vertex P.2 k).2.val:ℝ)-P.1.val+v*((h-k:ℕ):ℝ)|≤R

def terminalTubePathScore {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (b d v R F : ℝ) (ω : Site N → ℝᵒᵈ) (P : TerminalPath h) : ℝ := by
  classical
  exact if terminalTubeFits h v R P then
    max F (prefixScore (Seg.env (terminalSeg N t h j ht hj hpad P.1) ω) b d P.2 h)
  else F

def terminalTubeValue {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (b d v R F : ℝ) (ω : Site N → ℝᵒᵈ) : ℝ :=
  (Finset.univ : Finset (Option (TerminalPath h))).sup' ⟨none,Finset.mem_univ _⟩
    (fun P => match P with | none => F | some P => terminalTubePathScore ht hj hpad b d v R F ω P)

theorem terminalTubeValue_measurable {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (b d v R F : ℝ) : Measurable (terminalTubeValue ht hj hpad b d v R F) := by
  classical
  unfold terminalTubeValue
  let U (X : Option (TerminalPath h)) (ω : Site N → ℝᵒᵈ) :=
    match X with | none => F | some P => terminalTubePathScore ht hj hpad b d v R F ω P
  have hU (i : Option (TerminalPath h)) : Measurable (U i) := by
    cases i with
    | none => exact measurable_const
    | some P =>
      change Measurable (terminalTubePathScore ht hj hpad b d v R F · P)
      unfold terminalTubePathScore
      by_cases H : terminalTubeFits h v R P
      · simp only [if_pos H]
        exact measurable_const.max ((measurable_prefixScore P.2 b d h).comp
          (Measurable.of_eval fun _ => measurable_pi_apply _))
      · simp only [if_neg H]
        exact measurable_const
  convert Finset.measurable_sup' (s := (Finset.univ : Finset (Option (TerminalPath h))))
    ⟨none,Finset.mem_univ _⟩ (fun i _ => hU i) using 1
  funext ω
  exact (Finset.sup'_apply (⟨none,Finset.mem_univ _⟩ : (Finset.univ : Finset (Option (TerminalPath h))).Nonempty) U ω).symm

theorem terminalTubeValue_floor {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (b d v R F : ℝ) (ω : Site N → ℝᵒᵈ) : F≤terminalTubeValue ht hj hpad b d v R F ω := by
  unfold terminalTubeValue
  let U := fun X : Option (TerminalPath h) => match X with
    | none => F
    | some P => terminalTubePathScore ht hj hpad b d v R F ω P
  exact Finset.le_sup' U (Finset.mem_univ (none : Option (TerminalPath h)))

theorem terminalTubeValue_ge_path {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (b d v R F : ℝ) (ω : Site N → ℝᵒᵈ) (P : TerminalPath h)
    (hfit : terminalTubeFits h v R P) :
    prefixScore (Seg.env (terminalSeg N t h j ht hj hpad P.1) ω) b d P.2 h≤
      terminalTubeValue ht hj hpad b d v R F ω := by
  let U := fun X : Option (TerminalPath h) => match X with
    | none => F
    | some P => terminalTubePathScore ht hj hpad b d v R F ω P
  have H : terminalTubePathScore ht hj hpad b d v R F ω P≤terminalTubeValue ht hj hpad b d v R F ω :=
    Finset.le_sup' U (Finset.mem_univ (some P))
  unfold terminalTubePathScore at H
  rw [if_pos hfit] at H
  exact (le_max_right _ _).trans H

/-- Every candidate path satisfying the tube constraint reads only
coordinates in the indicated deterministic tube. -/
theorem terminalTubeValue_read {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (b d v R F : ℝ) {ω ω' : Site N → ℝᵒᵈ}
    (he : EqOn ω ω' (terminalTubeSet N t h j v R)) :
    terminalTubeValue ht hj hpad b d v R F ω=terminalTubeValue ht hj hpad b d v R F ω' := by
  unfold terminalTubeValue
  congr 1
  funext X
  cases X with
  | none => rfl
  | some P =>
    change terminalTubePathScore ht hj hpad b d v R F ω P=
      terminalTubePathScore ht hj hpad b d v R F ω' P
    unfold terminalTubePathScore
    split_ifs with hf
    · congr 1
      let U : Site h → ℝᵒᵈ := Seg.env (terminalSeg N t h j ht hj hpad P.1) ω
      let U' : Site h → ℝᵒᵈ := Seg.env (terminalSeg N t h j ht hj hpad P.1) ω'
      change @prefixScore h P.1 U b d P.2 h=@prefixScore h P.1 U' b d P.2 h
      rw [prefix_plane U b d P.2 h le_rfl,prefix_plane U' b d P.2 h le_rfl]
      congr 2
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      change OrderDual.ofDual (ω (translateSite N t (j-P.1.val) h ht (by omega) (vertex P.2 (k+1))))=
        OrderDual.ofDual (ω' (translateSite N t (j-P.1.val) h ht (by omega) (vertex P.2 (k+1))))
      rw [he (show translateSite N t (j-P.1.val) h _ _ (vertex P.2 (k+1))∈
        terminalTubeSet N t h j v R from by
          have htime := layer_vertex P.2 (k+1) (by omega)
          have hfit := hf (k+1) (by omega)
          change t<t+(vertex P.2 (k+1)).1.val ∧ t+(vertex P.2 (k+1)).1.val≤t+h ∧
            |((j-P.1.val+(vertex P.2 (k+1)).2.val:ℕ):ℝ)-j+
              v*((t+h:ℕ):ℝ)-v*((t+(vertex P.2 (k+1)).1.val:ℕ):ℝ)|≤R
          change (vertex P.2 (k+1)).1.val=k+1 at htime
          rw [htime]
          refine ⟨by omega,by omega,?_⟩
          rw [Nat.cast_add,Nat.cast_sub (by omega : P.1.val ≤ j)]
          have hEq : (j:ℝ)-P.1.val+(vertex P.2 (k+1)).2.val-j+
              v*((t+h:ℕ):ℝ)-v*((t+(k+1):ℕ):ℝ) =
             (vertex P.2 (k+1)).2.val-P.1.val+v*((h-(k+1):ℕ):ℝ) := by
            rw [Nat.cast_sub (by omega : k+1≤h)]
            push_cast;ring
          rw [hEq]
          exact hfit)]
    · rfl

/-- Tube separation is literal disjointness of the sets of lattice
coordinates, not merely uncorrelated maxima. -/
theorem terminalTubeSet_disjoint (N t h j j' : ℕ) (v R : ℝ)
    (hsep : 2*R < |(j:ℝ)-j'|) :
    Disjoint (terminalTubeSet N t h j v R) (terminalTubeSet N t h j' v R) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have H := abs_sub ( (x.2.val:ℝ)-j'+v*((t+h:ℕ):ℝ)-v*x.1.val)
    ((x.2.val:ℝ)-j+v*((t+h:ℕ):ℝ)-v*x.1.val)
  rw [show (x.2.val:ℝ)-j'+v*((t+h:ℕ):ℝ)-v*x.1.val-
    ((x.2.val:ℝ)-j+v*((t+h:ℕ):ℝ)-v*x.1.val)=(j:ℝ)-j' by ring] at H
  linarith only [H,hx.2.2,hy.2.2,hsep]

#print axioms terminalTubeValue_read
#print axioms terminalTubeSet_disjoint
end KpzJumpAudit.FiniteLPP
