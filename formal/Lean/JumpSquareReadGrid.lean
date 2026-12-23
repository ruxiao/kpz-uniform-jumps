import JumpActualReveal
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open Classical Set LPP
namespace KpzJumpAudit

def squareReadGrid (T : ℕ) : ReadGrid ((T+1)*T) (T*T) where
  bound := Nat.mul_le_mul_right T (Nat.le_succ T)
  site k := let ij := (@finProdFinEquiv T T).symm k
            (ij.1.val, (ij.2.val:ℤ))
  inj := by
    intro a b h
    apply (@finProdFinEquiv T T).symm.injective
    apply Prod.ext
    · apply Fin.ext
      exact congrArg Prod.fst h
    · apply Fin.ext
      have H := congrArg Prod.snd h
      change (((finProdFinEquiv.symm a).2.val:ℕ):ℤ)=(((finProdFinEquiv.symm b).2.val:ℕ):ℤ) at H
      exact_mod_cast H
  ordered := by
    intro a b hab
    let i := (@finProdFinEquiv T T).symm a
    let j := (@finProdFinEquiv T T).symm b
    change i.1.val<j.1.val at hab
    have hL : i.2.val+T*i.1.val < T*(i.1.val+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hR : T*(i.1.val+1)≤T*j.1.val := Nat.mul_le_mul_left T (by omega)
    have heA : finProdFinEquiv i=a := Equiv.apply_symm_apply _ _
    have heB : finProdFinEquiv j=b := Equiv.apply_symm_apply _ _
    rw [←heA,←heB]
    change i.2.val+T*i.1.val<j.2.val+T*j.1.val
    omega
  raw k :=
    let ij := (@finProdFinEquiv (T+1) T).symm k
    ((ij.1.val:ℤ)-1, (ij.2.val:ℤ))
  rawInj := by
    intro a b h
    apply (@finProdFinEquiv (T+1) T).symm.injective
    apply Prod.ext
    · apply Fin.ext
      have H := congrArg Prod.fst h
      change (((@finProdFinEquiv (T+1) T).symm a).1.val:ℤ)-1 =
        (((@finProdFinEquiv (T+1) T).symm b).1.val:ℤ)-1 at H
      omega
    · apply Fin.ext
      have H := congrArg Prod.snd h
      change (((finProdFinEquiv.symm a).2.val:ℕ):ℤ)=(((finProdFinEquiv.symm b).2.val:ℕ):ℤ) at H
      exact_mod_cast H
  leftIndex k := let ij := (@finProdFinEquiv T T).symm k
                 finProdFinEquiv (ij.1.succ,ij.2)
  rightIndex k := let ij := (@finProdFinEquiv T T).symm k
                  finProdFinEquiv (ij.1.castSucc,ij.2)
  leftAddr := by
    intro k
    simp
  rightAddr := by
    intro k
    simp

theorem square_read_grid_covers (T : ℕ) (n : ℕ) (x : ℤ)
    (hn : n<T) (hx : 0≤x) (hx' : x<(T:ℤ)) :
    ∃ k : Fin (T*T), (squareReadGrid T).site k=(n,x) := by
  let j : Fin T := ⟨x.toNat,by omega⟩
  refine ⟨finProdFinEquiv (⟨n,hn⟩,j),?_⟩
  change (let i := (@finProdFinEquiv T T).symm (finProdFinEquiv (⟨n,hn⟩,j));(i.1.val,(i.2.val:ℤ)))=(n,x)
  simp [j,Int.toNat_of_nonneg hx]

theorem reachable_cone_in_square (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (T : ℕ) (v : Site)
    (hv : (0:Site)≤v ∨ rightSource r u≤v) (ht : layer v+u<T) :
    ∃ k : Fin (T*T), (squareReadGrid T).site k=((layer v+u).toNat,v.1) := by
  have h1 : 0≤v.1 := by
    rcases hv with ha|hc
    · exact ha.1
    · exact hr.trans hc.1
  have h2 : -u≤v.2 := by
    rcases hv with ha|hc
    · exact (neg_nonpos.mpr hu).trans ha.2
    · exact hc.2
  have h3 : v.1≤layer v+u := by unfold layer; omega
  exact square_read_grid_covers T _ _ (by omega) h1 (h3.trans_lt ht)

theorem square_read_strict_padding (T : ℕ) (hT : 0<T) : T*T<(T+1)*T := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms reachable_cone_in_square
#print axioms square_read_strict_padding
end KpzJumpAudit
