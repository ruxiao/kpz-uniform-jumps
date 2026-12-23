import JumpSwitchChoice
import LPP.Shape.Expectation

noncomputable section
open Classical LPP
namespace KpzJumpAudit

theorem pathVertex_append_left {a b c : Site} (ρ : LPP.Path a b) (τ : LPP.Path b c)
    (i : ℕ) (hi : i≤ρ.length) : pathVertex (ρ.append τ) i=pathVertex ρ i := by
  induction ρ generalizing i with
  | nil =>
    have h : i=0 := by simpa [LPP.Path.length] using hi
    subst i
    rfl
  | cons e ρ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih τ i (by simpa [LPP.Path.length] using hi)

theorem pathVertex_append_right {a b c : Site} (ρ : LPP.Path a b) (τ : LPP.Path b c)
    (i : ℕ) : pathVertex (ρ.append τ) (ρ.length+i)=pathVertex τ i := by
  induction ρ with
  | nil => simp [LPP.Path.length]
  | cons e ρ ih =>
    rw [LPP.Path.length,show ρ.length+1+i=ρ.length+i+1 by omega]
    exact ih τ

theorem departure_eq_vertex_sum {a b : Site} (π : LPP.Path a b) (ω : Site→ℝ) :
    π.departure ω=∑ i∈Finset.range π.length,ω (pathVertex π i) := by
  induction π with
  | nil => simp [LPP.Path.length]
  | cons e ρ ih =>
    rw [LPP.Path.departure_cons,ih,LPP.Path.length,Finset.sum_range_succ']
    simp [pathVertexAux,add_comm]

theorem departure_congr_vertex {a b : Site} (π : LPP.Path a b) (ω η : Site→ℝ)
    (h : ∀ i<π.length,ω (pathVertex π i)=η (pathVertex π i)) :
    π.departure ω=π.departure η := by
  rw [departure_eq_vertex_sum,departure_eq_vertex_sum]
  exact Finset.sum_congr rfl (fun i hi=>h i (Finset.mem_range.mp hi))

def down : Site := (0,-1)

theorem up_to_self (v : Site) : Step (v+down) v := by
  right
  ext <;> simp [north,down]

theorem shift_all_right {a b : Site} (π : LPP.Path a b) (W ω : Site→ℝ)
    (h : ∀ i<π.length,W (pathVertex π i)=ω (pathVertex π i+down)) :
    (π.shift down).departure ω=π.departure W := by
  rw [LPP.Path.departure_shift]
  exact departure_congr_vertex π _ _ (fun i hi=>(h i hi).symm)

theorem double_vertical_splice {a z : Site} (π : LPP.Path a z) (W ω : Site→ℝ)
    (n : ℕ) (hn : n<π.length)
    (hR : ∀ i≤n,W (pathVertex π i)=ω (pathVertex π i+down))
    (hL : ∀ i, n < i → i < π.length →W (pathVertex π i)=ω (pathVertex π i))
    (hV : pathVertex π (n+1)=north (pathVertex π n)) :
    ∃ σ : LPP.Path (a+down) z, σ.departure ω=π.departure W+ω (pathVertex π n) := by
  obtain ⟨ρ,τ,hπ⟩ := pathVertex_split_step π n hn
  let x := pathVertex π n
  let y := pathVertex π (n+1)
  let e := pathVertex_step π n hn
  let σ : LPP.Path (a+down) z := (ρ.shift down).append (.cons (up_to_self x) (.cons e τ))
  have hlen : ρ.length=n := by
    have h := ρ.length_eq
    have H := pathVertex_layer π n hn.le
    omega
  have hτ : ∀ i<τ.length,n+1+i<π.length := by
    intro i hi
    have hl := τ.length_eq
    have H := pathVertex_layer π (n+1) (by omega)
    have HL := π.length_eq
    omega
  have pre : (ρ.shift down).departure ω=ρ.departure W := by
    apply shift_all_right
    intro i hi
    have h := hR i (by omega)
    have he : pathVertex π i=pathVertex ρ i := by
      calc
        _ = pathVertex (ρ.append (.cons e τ)) i := congrArg (fun β=>pathVertex β i) hπ
        _ = _ := pathVertex_append_left ρ _ i hi.le
    simpa only [he] using h
  have post : τ.departure ω=τ.departure W := by
    apply departure_congr_vertex
    intro i hi
    have he : pathVertex π (n+1+i)=pathVertex τ i := by
      calc
        _ = pathVertex (ρ.append (.cons e τ)) (n+1+i) := congrArg (fun β=>pathVertex β _) hπ
        _ = pathVertex (.cons e τ) (i+1) := by
          rw [←pathVertex_append_right ρ (.cons e τ) (i+1),hlen]
          congr 1
          omega
        _ = _ := rfl
    simpa only [he] using (hL _ (by omega) (hτ i hi)).symm
  refine ⟨σ,?_⟩
  have hp := congrArg (fun β : LPP.Path a z=>β.departure W) hπ
  rw [LPP.Path.departure_append,LPP.Path.departure_cons] at hp
  unfold σ
  rw [LPP.Path.departure_append,LPP.Path.departure_cons,LPP.Path.departure_cons,pre,post,hp]
  rw [hR n le_rfl]
  change ρ.departure W+(ω (x+down)+(ω x+τ.departure W))=
    ρ.departure W+(ω (x+down)+τ.departure W)+ω x
  ring

#print axioms double_vertical_splice
end KpzJumpAudit
