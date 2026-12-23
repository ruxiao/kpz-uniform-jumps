import JumpCompetitionBoundary
import LPP.Landscape.ActualBusemann

noncomputable section
open Classical LPP
namespace KpzJumpAudit

/-- Explicit unreachable state, rather than the placeholder zero used
by passageTo outside the reachable cone. -/
def pricedPathScore (ω : Site→ℝ) (p : ℝ) (a b : Site) : Score :=
  if h : a≤b then (p+passage ω h : ℝ) else ⊥

theorem priced_path_le_score (ω : Site→ℝ) (p : ℝ) {a b : Site} (π : LPP.Path a b) :
    (↑(p+π.departure ω) : Score)≤pricedPathScore ω p a b := by
  rw [pricedPathScore,dif_pos π.le,WithBot.coe_le_coe]
  exact add_le_add_right (π.departure_le ω) _

theorem priced_score_eq_path (ω : Site→ℝ) (p : ℝ) {a b : Site} (h : a≤b) :
    ∃ π : LPP.Path a b, pricedPathScore ω p a b=(↑(p+π.departure ω) : Score) := by
  obtain ⟨π,hπ⟩ := exists_geodesic ω h
  exact ⟨π,by rw [pricedPathScore,dif_pos h,hπ]⟩

theorem path_with_last {a b : Site} (π : LPP.Path a b) (h : a≠b) :
    ∃ (j : Site) (ρ : LPP.Path a j) (s : Step j b), π=ρ.append (LPP.Path.cons s (LPP.Path.nil b)) := by
  induction π with
  | nil => exact (h rfl).elim
  | @cons a t b e π ih =>
    by_cases ht : t=b
    · subst b
      rw [π.eq_nil]
      exact ⟨a,LPP.Path.nil a,e,rfl⟩
    · obtain ⟨j,ρ,s,he⟩ := ih ht
      exact ⟨j,LPP.Path.cons e ρ,s,by rw [he]; rfl⟩

def westPred (b : Site) : Site := (b.1-1,b.2)
def southPred (b : Site) : Site := (b.1,b.2-1)

theorem predecessor_cases {x b : Site} (s : Step x b) : x=westPred b ∨ x=southPred b := by
  rcases s with rfl|rfl
  · left; ext <;> simp [westPred,east]
  · right; ext <;> simp [southPred,north]

theorem westPred_step (b : Site) : Step (westPred b) b := by
  left; ext <;> simp [westPred,east]

theorem southPred_step (b : Site) : Step (southPred b) b := by
  right; ext <;> simp [southPred,north]

theorem predecessor_score_le (ω : Site→ℝ) (p : ℝ) (a x b : Site) (s : Step x b) :
    pricedPathScore ω p a x+(ω x:Score)≤pricedPathScore ω p a b := by
  by_cases h : a≤x
  · obtain ⟨ρ,hρ⟩ := priced_score_eq_path ω p h
    have H := priced_path_le_score ω p (ρ.append (LPP.Path.cons s (LPP.Path.nil b)))
    rw [hρ,←WithBot.coe_add]
    simpa [LPP.Path.departure_append,LPP.Path.departure_cons,LPP.Path.departure_nil,add_assoc] using H
  · simp [pricedPathScore,h]

/-- Exact Bellman recurrence for the real priced maximum on the
up-right integer lattice, including unreachable predecessors. -/
theorem priced_path_bellman (ω : Site→ℝ) (p : ℝ) (a b : Site) (h : a≠b) :
    pricedPathScore ω p a b = max
      (pricedPathScore ω p a (westPred b)+(ω (westPred b):Score))
      (pricedPathScore ω p a (southPred b)+(ω (southPred b):Score)) := by
  apply le_antisymm
  · by_cases hab : a≤b
    · obtain ⟨π,hπ⟩ := priced_score_eq_path ω p hab
      obtain ⟨x,ρ,s,he⟩ := path_with_last π h
      have H : pricedPathScore ω p a b=(↑(p+ρ.departure ω):Score)+(ω x:Score) := by
        rw [hπ,he,LPP.Path.departure_append,LPP.Path.departure_cons,LPP.Path.departure_nil,add_zero,
          ←WithBot.coe_add,add_assoc]
      have hle : pricedPathScore ω p a b≤pricedPathScore ω p a x+(ω x:Score) := by
        rw [H]
        exact add_le_add_left (priced_path_le_score ω p ρ) _
      rcases predecessor_cases s with hx|hx
      · rw [hx] at hle
        exact hle.trans (le_max_left _ _)
      · rw [hx] at hle
        exact hle.trans (le_max_right _ _)
    · simp [pricedPathScore,hab]
  · exact max_le (predecessor_score_le ω p a _ b (westPred_step b))
      (predecessor_score_le ω p a _ b (southPred_step b))

theorem priced_antidiag_bellman (ω : Site→ℝ) (p : ℝ) (a : Site) (t : ℤ) (h : layer a≤t) :
    (fun x=>pricedPathScore ω p a (site x (t+1))) =
      departureStep (fun x=>ω (site x t)) (fun x=>pricedPathScore ω p a (site x t)) := by
  funext x
  have hn : a≠site x (t+1) := fun he=>by rw [he,layer_site] at h; omega
  rw [priced_path_bellman ω p a _ hn]
  have hW : westPred (site x (t+1))=site (x-1) t := by ext <;> simp [westPred,site] <;> omega
  have hS : southPred (site x (t+1))=site x t := by ext <;> simp [southPred,site] <;> omega
  rw [hW,hS,departureStep]

#print axioms priced_path_bellman
#print axioms priced_antidiag_bellman
end KpzJumpAudit
