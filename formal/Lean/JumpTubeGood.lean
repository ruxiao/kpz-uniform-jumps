import JumpTerminalTubeLaw
import JumpTerminalProb

noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem terminalMaxScore_measurable {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (p q : ℝ) (μ : Measure ℝᵒᵈ) (useInput : Bool) :
    Measurable (terminalMaxScore ht hj hpad p q μ useInput) := by
  classical
  unfold terminalMaxScore
  let U := fun y => fun s => terminalScore ht hj hpad p q μ useInput s y
  have hU (y : Fin (h+1)) : Measurable (U y) := by
    unfold U terminalScore
    apply Measurable.add
    · exact (Seg.score_measurable _ _ _).comp (Measurable.of_eval fun _ =>
        (measurable_pi_apply _).comp continuous_weights.measurable)
    · cases useInput
      · exact measurable_const
      · exact measurable_centered ..
  convert Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (h+1))))
    Finset.univ_nonempty (fun y _ => hU y) using 1
  funext s
  exact (Finset.sup'_apply Finset.univ_nonempty U s).symm 

theorem terminalTube_le_max_floor {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (p q v R F : ℝ) (μ : Measure ℝᵒᵈ) (s : State) :
    terminalTubeValue ht hj hpad q (p-q) v R F (fromStationary N s)≤
      max F (terminalMaxScore ht hj hpad p q μ false s) := by
  classical
  unfold terminalTubeValue
  let U := fun X : Option (TerminalPath h) => match X with
    | none => F
    | some P => terminalTubePathScore ht hj hpad q (p-q) v R F (fromStationary N s) P
  obtain ⟨X,_,hX⟩ := Finset.exists_mem_eq_sup' (⟨none,Finset.mem_univ _⟩ : (Finset.univ : Finset (Option (TerminalPath h))).Nonempty) U
  change (Finset.univ.sup' _ U) ≤ _
  rw [hX]
  cases X with
  | none => exact le_max_left _ _
  | some P =>
    change terminalTubePathScore ht hj hpad q (p-q) v R F (fromStationary N s) P≤_
    unfold terminalTubePathScore
    split
    · apply max_le (le_max_left _ _)
      apply le_trans _ (le_max_right _ _)
      have h1 := (endpointScore_le_iff P.1
        (Seg.env (terminalSeg N t h j ht hj hpad P.1) (fromStationary N s)) q (p-q) _).mp le_rfl P.2
      have H := terminalScore_le_max ht hj hpad p q μ false s P.1
      change Seg.score (terminalSeg N t h j ht hj hpad P.1) (fromStationary N s) q (p-q)+0 ≤ _ at H
      rw [add_zero] at H
      exact h1.trans H
    · exact le_max_left _ _

/-- When the actual free maximum is confined and above the floor, the
restricted tube is exactly the original free maximum. -/
theorem terminalTube_good_eq {N T t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (μ : Measure ℝᵒᵈ) (p q K κ z : ℝ) (s : State) (hA : 0<timeScale T μ q (p-q))
    (hgood : s ∉ terminalBad (T:=T) ht hj hpad μ p q K κ z) :
    let A := timeScale T μ q (p-q)
    let W := timeWidth T μ q (p-q) K
    let v := (preferredPos T μ q (p-q):ℝ)/T
    terminalTubeValue ht hj hpad q (p-q) v ((6*z/κ+1)*W) (-z*A) (fromStationary N s)=
      terminalMaxScore ht hj hpad p q μ false s := by
  classical
  let A := timeScale T μ q (p-q)
  let W := timeWidth T μ q (p-q) K
  let v := (preferredPos T μ q (p-q):ℝ)/T
  let M := terminalMaxScore ht hj hpad p q μ false s
  have hg := not_not.mp hgood false
  have hlow : -z*A≤M := (le_div_iff₀ hA).mp hg.1
  apply le_antisymm
  · exact (terminalTube_le_max_floor ht hj hpad p q v _ _ μ s).trans_eq (max_eq_right hlow)
  · obtain ⟨y,_,hy⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (h+1))).Nonempty)
      (terminalScore ht hj hpad p q μ false s)
    let a := terminalSeg N t h j ht hj hpad y
    obtain ⟨P,hP⟩ := endpointScore_attained y (Seg.env a (fromStationary N s)) q (p-q)
    have hScore : prefixScore (Seg.env a (fromStationary N s)) q (p-q) P h=Seg.score a (fromStationary N s) q (p-q) := hP.symm
    have hMax : terminalScore ht hj hpad p q μ false s y=M := hy.symm
    have hEq : prefixScore (Seg.env a (fromStationary N s)) q (p-q) P h=M := by
      rw [hScore]
      change Seg.score a (fromStationary N s) q (p-q)+0=M at hMax
      simpa only [add_zero] using hMax
    have hfit : terminalTubeFits h v ((6*z/κ+1)*W) ⟨y,P⟩ := by
      intro k hk
      have H := hg.2.2 y P hMax hScore k h hk le_rfl
      have he : Seg.pathMoving a P v k-Seg.pathMoving a P v h =
          ((vertex P k).2.val:ℝ)-y.val+v*((h-k:ℕ):ℝ) := by
        change ((j-y.val:ℕ):ℝ)+(vertex P k).2.val-v*(t+k)-
          (((j-y.val:ℕ):ℝ)+(vertex P h).2.val-v*(t+h))=_
        rw [vertex_after_end P h le_rfl,Nat.cast_sub hk]
        push_cast
        ring
      change |(vertex P k).2.val-y.val+v*((h-k:ℕ):ℝ)|≤_
      rwa [he] at H
    change M≤terminalTubeValue ht hj hpad q (p-q) v ((6*z/κ+1)*W) (-z*A) (fromStationary N s)
    rw [←hEq]
    exact terminalTubeValue_ge_path ht hj hpad q (p-q) v ((6*z/κ+1)*W) (-z*A) (fromStationary N s) ⟨y,P⟩ hfit

#print axioms terminalTube_good_eq
end KpzJumpAudit.FiniteLPP
