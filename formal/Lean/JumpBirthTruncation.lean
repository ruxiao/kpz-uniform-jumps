import JumpBirthSpaceTimeIntensity

noncomputable section
open Classical Set LPP LPP.Landscape LPP.Stationary LPP.Profile
namespace KpzJumpAudit

theorem backTrace_add (F : ℤ→Row) (k l : ℕ) (t x : ℤ) :
    backTrace F (k+l) t x=backTrace F l (t-(k:ℤ)) (backTrace F k t x) := by
  induction k generalizing t x with
  | zero=>simp [backTrace]
  | succ k ih=>
    rw [show k+1+l=k+l+1 by omega,backTrace,ih]
    rw [backTrace,show t-1-(k:ℤ)=t-((k+1:ℕ):ℤ) by push_cast;ring]

theorem actualBirthAt_trace (B C : BusemannField) (k : ℕ) (t x : ℤ) (ω : Environment) :
    ω∈actualBirthAt B C k t x ↔
      ∃ y, (∀ i≤k,backTrace (fun t=>H t (actualTiltState B ω)) i (t+k) y=
        backTrace (fun t=>H t (actualTiltState C ω)) i (t+k) y) ∧
        backTrace (fun t=>H t (actualTiltState B ω)) k (t+k) y=x ∧
        pairBirth (fun t=>H t (actualTiltState B ω)) (fun t=>H t (actualTiltState C ω)) t x := by
  unfold actualBirthAt actualPairLabel
  apply exists_congr
  intro y
  rw [pairLabel_trace _ _ (t-1) (k+1) 1 (by omega) (by omega)]
  rw [show k+1-1=k by omega,show t-1+((k+1:ℕ):ℤ)=t+k by push_cast;ring,
    show t-1+(1:ℕ)=t by norm_num]

/-- A surviving birth can be truncated to any earlier terminal layer
above its birth without changing the birth site or common path. -/
theorem actualBirthAt_truncate (B C : BusemannField) (k l : ℕ) (hlk : l≤k) (t x : ℤ) :
    actualBirthAt B C k t x⊆actualBirthAt B C l t x := by
  intro ω h
  obtain ⟨y,Hc,Hx,Hb⟩ := (actualBirthAt_trace B C k t x ω).mp h
  let F := fun t=>H t (actualTiltState B ω)
  let G := fun t=>H t (actualTiltState C ω)
  let z := backTrace F (k-l) (t+k) y
  have hz : z=backTrace G (k-l) (t+k) y := Hc _ (by omega)
  have ht : t+(k:ℤ)-((k-l:ℕ):ℤ)=t+(l:ℤ) := by rw [Nat.cast_sub hlk];ring
  have H (i : ℕ) (hi : i≤l) :
      backTrace F i (t+l) z=backTrace G i (t+l) z := by
    have HH := Hc (k-l+i) (by omega)
    rw [backTrace_add,backTrace_add,ht,←hz] at HH
    exact HH
  have HH := backTrace_add F (k-l) l (t+k) y
  rw [ht,show k-l+l=k by omega] at HH
  have HH' : backTrace F l (t+l) z=x := HH.symm.trans Hx
  exact (actualBirthAt_trace B C l t x ω).mpr ⟨z,H,HH',Hb⟩

#print axioms actualBirthAt_truncate
end KpzJumpAudit
