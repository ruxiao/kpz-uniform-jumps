import JumpStationaryPassage

noncomputable section
open MeasureTheory LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem ray_layer_fst (s : State) (x : LPP.Site) (h : ℕ) :
    LPP.layer (ray s x h)=LPP.layer x+h ∧
      x.1≤(ray s x h).1 ∧ (ray s x h).1≤x.1+h := by
  induction h with
  | zero => simp [ray]
  | succ h ih =>
    have H := ray_step s x h
    have he := H.layer_eq
    constructor
    · rw [he,ih.1];push_cast;ring
    · rcases H with H|H
      · rw [H]; simp only [LPP.east]
        constructor <;> omega
      · rw [H]; simp only [LPP.north]
        constructor <;> omega

theorem reflected_ray_endpoint (s : State) (t h j : ℕ) (hj : h≤ j) :
    ∃ y : Fin (h+1),ray s (reflectedAt (t+h) j) h=reflectedAt t (j-y.val) := by
  let x := reflectedAt (t+h) j
  let k := ray s x h
  obtain ⟨hl,hlo,hhi⟩ := ray_layer_fst s x h
  have h1 : -(j:ℤ)≤k.1 := hlo
  have h2 : k.1≤-(j:ℤ)+h := hhi
  let e := (k.1+j).toNat
  have he : (e:ℤ)=k.1+j := Int.toNat_of_nonneg (by omega)
  have het : e≤ h := by omega
  refine ⟨⟨e,by omega⟩,?_⟩
  change k=reflectedAt t (j-e)
  apply Prod.ext
  · unfold reflectedAt
    change k.1= -((j-e:ℕ):ℤ)
    omega
  · change k.2=((j-e:ℕ):ℤ)-(t:ℤ)
    change LPP.layer k=LPP.layer x+h at hl
    unfold LPP.layer x reflectedAt at hl
    push_cast at hl
    omega

/-- The stationary-initialized terminal maximum is the actual centered
cocycle increment, exactly and independently of any tie. -/
theorem terminalMax_eq_centered {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (p q : ℝ) (μ : Measure ℝᵒᵈ) (s : State) (hs : ∀ v, Update v s) :
    terminalMaxScore ht hj hpad p q μ true s=
      centered p q (reflectedAt (t+h) j) (reflectedAt t (j-preferredPos h μ q (p-q))) s := by
  let x := reflectedAt (t+h) j
  let i₀ := reflectedAt t (j-preferredPos h μ q (p-q))
  have hScore (y : Fin (h+1)) :
      terminalScore ht hj hpad p q μ true s y=
        LPP.passage (weights s) (reflectedAt_reachable t h j y.val (by omega) (by omega))-
        increment s x (reflectedAt t (j-y.val)) + centered p q x i₀ s := by
    rw [terminalScore]
    simp only [if_true]
    rw [terminal_score_eq_passage]
    change _+centered p q (reflectedAt t (j-y.val)) i₀ s=_
    have H := centered_add p q s x (reflectedAt t (j-y.val)) i₀
    have he : centered p q x (reflectedAt t (j-y.val)) s=
      increment s x (reflectedAt t (j-y.val))-q*(h:ℝ)-(p-q)*y.val := by
      unfold centered x reflectedAt
      simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_neg,Int.cast_natCast]
      rw [Nat.cast_sub (by omega : y.val≤ j)]
      push_cast
      rw [Nat.cast_sub (by omega : y.val≤j)]
      ring
    rw [he] at H
    linarith only [H]
  apply le_antisymm
  · obtain ⟨y,_,hy⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (h+1))).Nonempty)
      (terminalScore ht hj hpad p q μ true s)
    change terminalMaxScore ht hj hpad p q μ true s=_ at hy
    rw [hy,hScore]
    have H := passage_le_increment hs (reflectedAt_reachable t h j y.val (by omega) (by omega))
    linarith only [H]
  · obtain ⟨y,hy⟩ := reflected_ray_endpoint s t h j hj
    obtain ⟨P,hP⟩ := ray_prefix hs x h
    have heq : LPP.passage (weights s) (reflectedAt_reachable t h j y.val (by omega) (by omega))=
        increment s x (reflectedAt t (j-y.val)) := by
      change ray s x h=reflectedAt t (j-y.val) at hy
      let P' : LPP.Path x (reflectedAt t (j-y.val)) := hy ▸ P
      have hP' : P'.departure (weights s)=increment s x (reflectedAt t (j-y.val)) := by
        have cast_departure {a b c : LPP.Site} (e : b=c) (Q : LPP.Path a b) :
            (e ▸ Q : LPP.Path a c).departure (weights s)=Q.departure (weights s) := by
          subst c
          rfl
        exact (cast_departure hy P).trans (hP.trans (congrArg (increment s x) hy))
      exact le_antisymm (passage_le_increment hs _) (hP' ▸ P'.departure_le _)
    have H := terminalScore_le_max ht hj hpad p q μ true s y
    rw [hScore,heq,sub_self,zero_add] at H
    exact H

#print axioms reflected_ray_endpoint
#print axioms terminalMax_eq_centered
end KpzJumpAudit.FiniteLPP
