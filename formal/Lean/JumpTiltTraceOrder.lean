import JumpBirthCopy

noncomputable section
open Classical LPP.Profile
namespace KpzJumpAudit

/-- Backward trace for any actual layer-indexed height family, using
the deterministic strict-or-left tie rule. -/
def backTrace (F : ℤ→Row) : ℕ→ℤ→ℤ→ℤ
  | 0,_,x=>x
  | n+1,t,x=>backTrace F n (t-1) (rowParent (F (t-1)) x)

theorem backTrace_terminal_mono (F : ℤ→Row) (n : ℕ) (t : ℤ) :
    Monotone (backTrace F n t) := by
  induction n generalizing t with
  | zero=>exact monotone_id
  | succ n ih=>exact (ih (t-1)).comp (rowParent_mono (F (t-1)))

theorem backTrace_tilt_order (F G : ℤ→Row) (h : ∀ t x,F t x-F t (x-1)≤G t x-G t (x-1))
    (n : ℕ) (t x : ℤ) : backTrace F n t x≤backTrace G n t x := by
  induction n generalizing t x with
  | zero=>exact le_rfl
  | succ n ih=>
    exact (ih (t-1) (rowParent (F (t-1)) x)).trans
      (backTrace_terminal_mono G n (t-1) (rowParent_order (F (t-1)) (G (t-1)) (h (t-1)) x))

/-- When outer tilts have not separated before depth k, every
intermediate tilt has the identical backward trace up to k. -/
theorem backTrace_common_prefix (F G H : ℤ→Row)
    (hFG : ∀ t x,F t x-F t (x-1)≤G t x-G t (x-1))
    (hGH : ∀ t x,G t x-G t (x-1)≤H t x-H t (x-1))
    (k : ℕ) (t x : ℤ)
    (he : ∀ n≤k,backTrace F n t x=backTrace H n t x) :
    ∀ n≤k,backTrace G n t x=backTrace F n t x := by
  intro n hn
  exact ((backTrace_tilt_order G H hGH n t x).trans_eq (he n hn).symm).antisymm
    (backTrace_tilt_order F G hFG n t x)

/-- One-step extension at the bottom of a backward trace. -/
theorem backTrace_succ_last (F : ℤ→Row) (n : ℕ) (t x : ℤ) :
    backTrace F (n+1) t x=rowParent (F (t-(n:ℤ)-1)) (backTrace F n t x) := by
  induction n generalizing t x with
  | zero=>simp [backTrace]
  | succ n ih=>
    rw [backTrace,ih]
    have he : t-1-(n:ℤ)-1=t-((n+1:ℕ):ℤ)-1 := by push_cast;ring
    rw [he]
    rfl

/-- Refinement of a tilt cell with a surviving birth preserves a
witnessing terminal and the common trace, and has exactly one cell
where the first differing arrow occurs. -/
theorem surviving_birth_refinement (m k : ℕ) (hm : 0<m) (F : ℕ→ℤ→Row)
    (horder : ∀ j l,j≤l→∀ t x,F j t x-F j t (x-1)≤F l t x-F l t (x-1))
    (t x : ℤ)
    (hcommon : ∀ n≤k,backTrace (F 0) n t x=backTrace (F m) n t x)
    (hsplit : backTrace (F 0) (k+1) t x≠backTrace (F m) (k+1) t x) :
    ∃! j : ℕ,j<m ∧
      (∀ n≤k,backTrace (F j) n t x=backTrace (F (j+1)) n t x) ∧
      backTrace (F j) (k+1) t x≠backTrace (F (j+1)) (k+1) t x := by
  let y := backTrace (F 0) k t x
  let z := fun j=>backTrace (F j) (k+1) t x
  have hz (j : ℕ) (hj : j≤m) : z j=y-1 ∨ z j=y := by
    have he := backTrace_common_prefix (F 0) (F j) (F m) (horder 0 j (Nat.zero_le _)) (horder j m hj) k t x hcommon k le_rfl
    unfold z
    rw [backTrace_succ_last,he]
    unfold rowParent y
    split <;> simp
  have hmz : Monotone z := fun j l hj=>backTrace_tilt_order (F j) (F l) (horder j l hj) (k+1) t x
  have hzero : z 0=y-1 := by
    rcases hz 0 (Nat.zero_le _) with h|h
    · exact h
    · have H := hmz (Nat.zero_le m)
      rcases hz m le_rfl with h'|h'
      · omega
      · exact False.elim (hsplit (h.trans h'.symm))
  have hlast : z m=y := by
    rcases hz m le_rfl with h|h
    · exact False.elim (hsplit (hzero.trans h.symm))
    · exact h
  let j := Nat.find (show ∃ j : ℕ,z j=y from ⟨m,hlast⟩)
  have hj : j≤m := Nat.find_min' _ hlast
  have hjpos : 0<j := by
    by_contra! h
    have hspec := Nat.find_spec (show ∃ j : ℕ,z j=y from ⟨m,hlast⟩)
    change z j=y at hspec
    have hj0 : j=0 := by omega
    rw [hj0,hzero] at hspec
    omega
  have hprev : z (j-1)=y-1 := by
    rcases hz (j-1) (by omega) with h|h
    · exact h
    · exact False.elim ((Nat.find_min (show ∃ j : ℕ,z j=y from ⟨m,hlast⟩) (show j-1<j by omega)) h)
  have hspec : z j=y := Nat.find_spec (show ∃ j : ℕ,z j=y from ⟨m,hlast⟩)
  refine ⟨j-1,⟨by omega,?_,?_⟩,?_⟩
  · intro n hn
    exact (backTrace_common_prefix (F 0) (F (j-1)) (F m) (horder _ _ (by omega)) (horder _ _ (by omega)) k t x hcommon n hn).trans
      (backTrace_common_prefix (F 0) (F (j-1+1)) (F m) (horder _ _ (by omega)) (horder _ _ (by omega)) k t x hcommon n hn).symm
  · change z (j-1)≠z (j-1+1)
    rw [show j-1+1=j by omega,hprev,hspec]
    omega
  · intro l hl
    have hne : z l≠z (l+1) := hl.2.2
    have hlo : z l=y-1 := by
      rcases hz l hl.1.le with h|h
      · exact h
      · have hM := hmz (show l≤l+1 by omega)
        rcases hz (l+1) hl.1 with h'|h'
        · omega
        · exact False.elim (hne (h.trans h'.symm))
    have hhi : z (l+1)=y := by
      rcases hz (l+1) hl.1 with h|h
      · exact False.elim (hne (hlo.trans h.symm))
      · exact h
    have h₁ : j≤l+1 := Nat.find_min' _ hhi
    have h₂ : l<j := by
      by_contra! hh
      have HH := hmz hh
      rw [hspec,hlo] at HH
      omega
    omega

#print axioms backTrace_tilt_order
#print axioms surviving_birth_refinement
end KpzJumpAudit
