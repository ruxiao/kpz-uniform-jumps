import JumpSubPath

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def PieceStop (S X : ℕ → ℝ) (H R : ℝ) (i j : ℕ) : Prop :=
  H≤S j-S i ∨ R≤|X j-X i|

def CompletePiece (S X : ℕ → ℝ) (H R : ℝ) (i j : ℕ) : Prop :=
  i<j ∧ PieceStop S X H R i j ∧ ∀ k, i<k → k<j → ¬PieceStop S X H R i k

def RemainderGood (S X : ℕ → ℝ) (H R : ℝ) (i n : ℕ) : Prop :=
  i≤n ∧ ∀ k, i<k → k≤n → ¬PieceStop S X H R i k

inductive PieceChain (S X : ℕ → ℝ) (H R : ℝ) (n : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Prop
| nil (i : ℕ) : RemainderGood S X H R i n → PieceChain S X H R n i [] i
| cons (i j : ℕ) (L : List (ℕ × ℕ)) (r : ℕ) : CompletePiece S X H R i j →
    j≤n → PieceChain S X H R n j L r → PieceChain S X H R n i ((i,j)::L) r

/-- Greedy first-stop segmentation always terminates and returns
disjoint successive completed pieces plus one incomplete remainder. -/
theorem pieceChain_exists (S X : ℕ → ℝ) (H R : ℝ) (n : ℕ) (i : ℕ) (hi : i≤n) :
    ∃ L r, PieceChain S X H R n i L r := by
  classical
  suffices h : ∀ k : ℕ, ∀ i, i≤n → n-i=k → ∃ L r, PieceChain S X H R n i L r by
    exact h (n-i) i hi rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi hk
    by_cases hstop : ∃ j,i<j ∧ j≤n ∧ PieceStop S X H R i j
    · let j := Nat.find hstop
      obtain ⟨hij,hjn,hj⟩ := Nat.find_spec hstop
      have hmin : ∀ t, i<t → t<j → ¬PieceStop S X H R i t := by
        intro t hit ht hs
        have h := Nat.find_min' hstop ⟨hit,ht.le.trans hjn,hs⟩
        omega
      obtain ⟨L,r,hr⟩ := ih (n-j) (by omega) j hjn rfl
      exact ⟨(i,j)::L,r,PieceChain.cons i j L r ⟨hij,hj,hmin⟩ hjn hr⟩
    · exact ⟨[],i,PieceChain.nil i ⟨hi,fun j hij hj hs => hstop ⟨j,hij,hj,hs⟩⟩⟩

theorem PieceChain.bounds {S X : ℕ → ℝ} {H R : ℝ} {n i r : ℕ} {L : List (ℕ×ℕ)}
    (h : PieceChain S X H R n i L r) :
    i≤r ∧ r≤n ∧ RemainderGood S X H R r n ∧
      (∀ a∈L,i≤a.1 ∧ a.1<a.2 ∧ a.2≤r ∧ CompletePiece S X H R a.1 a.2) ∧
      L.Pairwise (fun a b => a.2≤b.1) := by
  induction h with
  | nil i h => exact ⟨le_rfl,h.1,h,by simp,by simp⟩
  | cons i j L r hcomp hj hchain ih =>
    obtain ⟨hjr,hrn,hrem,hall,hpair⟩ := ih
    refine ⟨hcomp.1.le.trans hjr,hrn,hrem,?_,List.pairwise_cons.mpr ⟨?_,hpair⟩⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨le_rfl,hcomp.1,hjr,hcomp⟩
      · obtain ⟨h1,h2,h3,h4⟩ := hall a h
        exact ⟨hcomp.1.le.trans h1,h2,h3,h4⟩
    · intro a ha
      exact (hall a ha).1

theorem PieceChain.score_sum {S X : ℕ → ℝ} {H R : ℝ} {n i r : ℕ} {L : List (ℕ×ℕ)}
    (h : PieceChain S X H R n i L r) :
    (L.map (fun a => S a.2-S a.1)).sum=S r-S i := by
  induction h with
  | nil i h => simp
  | cons i j L r hcomp hj hchain ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem CompletePiece.upper {S X : ℕ → ℝ} {H R : ℝ} {i j : ℕ}
    (hH : 0<H) (hR : 0<R) (h : CompletePiece S X H R i j)
    (hstep : ∀ k, i≤k → k<j → S (k+1)-S k≤H)
    (hmove : ∀ k, i≤k → k<j → |X (k+1)-X k|≤1) :
    S j-S i≤2*H ∧ ∀ k,i≤k → k≤j → |X k-X i|≤R+1 := by
  have hij := h.1
  have hprev : S (j-1)-S i<H ∧ |X (j-1)-X i|<R := by
    by_cases hji : j-1=i
    · simp [hji,hH,hR]
    · have hh := h.2.2 (j-1) (by omega) (by omega)
      exact not_or.mp hh |>.imp (fun h => lt_of_not_ge h) (fun h => lt_of_not_ge h)
  have h1 := hstep (j-1) (by omega) (by omega)
  have h2 := hmove (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤j)] at h1 h2
  refine ⟨by linarith only [hprev.1,h1],?_⟩
  intro k hik hkj
  rcases lt_or_eq_of_le hkj with hk | heq
  · rcases lt_or_eq_of_le hik with hki | rfl
    · have hh := (not_or.mp (h.2.2 k hki hk)).2
      exact (lt_of_not_ge hh).le.trans (by linarith)
    · simp;linarith
  · subst k
    rw [show X j-X i=(X j-X (j-1))+(X (j-1)-X i) by ring]
    exact (abs_add_le _ _).trans (by linarith only [h2,hprev.2])

theorem RemainderGood.upper {S X : ℕ → ℝ} {H R : ℝ} {i n : ℕ}
    (hH : 0<H) (hR : 0<R) (h : RemainderGood S X H R i n) :
    S n-S i≤H ∧ ∀ k,i≤k → k≤n → |X k-X i|≤R := by
  refine ⟨?_,?_⟩
  · rcases lt_or_eq_of_le h.1 with hlt | hEq
    · exact (lt_of_not_ge (not_or.mp (h.2 n hlt le_rfl)).1).le
    · simp [hEq,hH.le]
  · intro k hik hkn
    rcases lt_or_eq_of_le hik with hlt | hEq
    · exact (lt_of_not_ge (not_or.mp (h.2 k hlt hkn)).2).le
    · simp [hEq,hR.le]

/-- A complete piece has a cell-test witness if its score is at least
-H. If the score is smaller, it pays the full negative penalty. -/
theorem CompletePiece.success {S X : ℕ → ℝ} {H R : ℝ} {i j : ℕ}
    (h : CompletePiece S X H R i j) (hs : -H≤S j-S i) :
    H≤S j-S i ∨ ((R≤X j-X i ∨ X j-X i≤-R) ∧ -H≤S j-S i) := by
  rcases h.2.1 with hscore | hlong
  · exact Or.inl hscore
  · exact Or.inr ⟨(le_abs.mp hlong).elim Or.inl (fun h => Or.inr (by linarith)),hs⟩

/-- If fewer than a quarter of completed pieces are successful, their
combined score (including the remainder) is at most H(1-l/4). -/
theorem pieceChain_score_penalty {S X : ℕ → ℝ} {H R : ℝ} {n i r : ℕ} {L : List (ℕ×ℕ)}
    (hH : 0<H) (hR : 0<R) (h : PieceChain S X H R n i L r)
    (hstep : ∀ k, i≤k → k<n → S (k+1)-S k≤H)
    (hmove : ∀ k, i≤k → k<n → |X (k+1)-X k|≤1) :
    let k := (L.filter (fun a => decide (-H≤S a.2-S a.1))).length
    S n-S i≤H*(1+3*k-L.length:ℝ) := by
  classical
  dsimp only
  induction h with
  | nil i h =>
    simpa using (RemainderGood.upper hH hR h).1
  | cons i j L r hcomp hj hchain ih =>
    have hi := hcomp.1.le
    have ih' := ih (fun k hk hkn => hstep k (hi.trans hk) hkn) (fun k hk hkn => hmove k (hi.trans hk) hkn)
    have hu := (CompletePiece.upper hH hR hcomp
      (fun k hk hkj => hstep k hk (hkj.trans_le hj)) (fun k hk hkj => hmove k hk (hkj.trans_le hj))).1
    by_cases hs : -H≤S j-S i
    · simp only [List.filter_cons,hs,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hu,ih']
    · simp only [List.filter_cons,hs,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,List.length_cons,Nat.cast_add,Nat.cast_one]
      have hbad := lt_of_not_ge hs
      linarith only [hbad,ih']

#print axioms pieceChain_exists
#print axioms pieceChain_score_penalty
end KpzJumpAudit.FiniteLPP
