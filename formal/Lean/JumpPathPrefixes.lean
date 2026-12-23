import JumpMeasurableOptimizer

noncomputable section
open Classical LPP
namespace KpzJumpAudit

def pathVertexAux : (n : ℕ) → {a b : Site} → LPP.Path a b → Site
  | 0, a, _, _ => a
  | _+1, _, b, .nil _ => b
  | n+1, _, _, .cons _ π => pathVertexAux n π

abbrev pathVertex {a b : Site} (π : LPP.Path a b) (n : ℕ) : Site := pathVertexAux n π

theorem pathVertex_start {a b : Site} (π : LPP.Path a b) : pathVertex π 0=a := rfl

theorem pathVertex_end {a b : Site} (π : LPP.Path a b) : pathVertex π π.length=b := by
  induction π with
  | nil => rfl
  | cons _ _ ih => simpa [LPP.Path.length,pathVertex,pathVertexAux] using ih

theorem pathVertex_step {a b : Site} (π : LPP.Path a b) (n : ℕ) (h : n<π.length) :
    Step (pathVertex π n) (pathVertex π (n+1)) := by
  induction π generalizing n with
  | nil => simp [LPP.Path.length] at h
  | cons s q ih =>
    cases n with
    | zero => exact s
    | succ n => exact ih n (by simpa [LPP.Path.length] using h)

theorem pathVertex_layer {a b : Site} (π : LPP.Path a b) (n : ℕ) (h : n≤π.length) :
    layer (pathVertex π n)=layer a+n := by
  induction n with
  | zero => simp [pathVertex,pathVertexAux]
  | succ n ih =>
    rw [(pathVertex_step π n (by omega)).layer_eq,ih (by omega)]
    omega

theorem pathVertex_split {a b : Site} (π : LPP.Path a b) (n : ℕ) (h : n≤π.length) :
    ∃ (ρ : LPP.Path a (pathVertex π n)) (τ : LPP.Path (pathVertex π n) b), π=ρ.append τ := by
  induction π generalizing n with
  | nil =>
    have hn : n=0 := by simpa [LPP.Path.length] using h
    subst n
    exact ⟨.nil _, .nil _, rfl⟩
  | cons s q ih =>
    cases n with
    | zero => exact ⟨.nil _, .cons s q, rfl⟩
    | succ n =>
      have hn : n≤q.length := by simpa [LPP.Path.length] using h
      obtain ⟨ρ,τ,H⟩ := ih n hn
      exact ⟨.cons s ρ,τ,by
        change LPP.Path.cons s q=LPP.Path.cons s (ρ.append τ)
        exact congrArg (LPP.Path.cons s) H⟩

theorem pathVertex_split_step {a b : Site} (π : LPP.Path a b) (n : ℕ) (h : n<π.length) :
    ∃ (ρ : LPP.Path a (pathVertex π n)) (τ : LPP.Path (pathVertex π (n+1)) b),
      π=ρ.append (.cons (pathVertex_step π n h) τ) := by
  induction π generalizing n with
  | nil => simp [LPP.Path.length] at h
  | cons s q ih =>
    cases n with
    | zero => exact ⟨.nil _,q,rfl⟩
    | succ n =>
      obtain ⟨ρ,τ,H⟩ := ih n (by simpa [LPP.Path.length] using h)
      refine ⟨.cons s ρ,τ,?_⟩
      change LPP.Path.cons s q=LPP.Path.cons s (ρ.append (.cons _ τ))
      exact congrArg (LPP.Path.cons s) H

theorem pathVertex_adjacent_optimal {a b : Site} (ω : Site→ℝ) (p : ℝ)
    (π : LPP.Path a b) (hπ : π.IsGeodesic ω) (n : ℕ) (h : n<π.length) :
    pricedPathScore ω p a (pathVertex π (n+1)) =
      pricedPathScore ω p a (pathVertex π n)+(ω (pathVertex π n):Score) := by
  obtain ⟨ρ,τ,H⟩ := pathVertex_split_step π n h
  let e := pathVertex_step π n h
  have hρ : ρ.IsGeodesic ω := geodesic_prefix ω ρ (.cons e τ) (H ▸ hπ)
  let Q : LPP.Path (pathVertex π n) (pathVertex π (n+1)) := .cons e (.nil _)
  have hEq : π=(ρ.append Q).append τ := by
    rw [LPP.Path.append_assoc]
    exact H
  have hρQ : (ρ.append Q).IsGeodesic ω := geodesic_prefix ω (ρ.append Q) τ (hEq ▸ hπ)
  unfold LPP.Path.IsGeodesic at hρ hρQ
  rw [pricedPathScore,dite_eq_left (ρ.append Q).le,←hρQ,pricedPathScore,dite_eq_left ρ.le,←hρ,
    LPP.Path.departure_append,←WithBot.coe_add,add_assoc]
  simp [Q]

#print axioms pathVertex_split_step
#print axioms pathVertex_adjacent_optimal
end KpzJumpAudit
