module

public import LPP.Tube.Basic
public import LPP.LowerTail.MarkTerminalVisit
import Mathlib.Tactic.Linarith

/-! # Connecting the selected pieces at a common vertex, p. 45

Both exchanged pieces stay inside the original region. A cap on all scores
therefore gives a lower bound for the piece joining the chosen endpoints.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Tube

variable {S : Set Site} {x y z w v : Site} {ω : Site → ℝ} {p q h T H : ℝ}

private theorem swap_mem (a : Path x v) (b : Path v y) (c : Path z v) (d : Path v w)
    (ha : ∀ t, (a.append b).Visits t → t ∈ S)
    (hb : ∀ t, (c.append d).Visits t → t ∈ S) :
    (⟨z,y,c.append b⟩ : Piece) ∈ pieces S := by
  change ∀ t, (c.append b).Visits t → t ∈ S
  intro t ht
  rw [Path.visits_iff_mem_insert, Path.departureSites_append,
    Finset.mem_insert, Finset.mem_union] at ht
  rcases ht with rfl | hc | hb'
  · exact ha _ (a.append b).visits_end
  · apply hb
    rw [Path.visits_iff_mem_insert, Path.departureSites_append, Finset.mem_insert,
      Finset.mem_union]
    exact Or.inr (Or.inl hc)
  · apply ha
    rw [Path.visits_iff_mem_insert, Path.departureSites_append, Finset.mem_insert,
      Finset.mem_union]
    exact Or.inr (Or.inr hb')

private theorem exchange_at {a : Path x y} {b : Path z w}
    (ha : ∀ t, a.Visits t → t ∈ S) (hb : ∀ t, b.Visits t → t ∈ S)
    (hua : h < a.rowScore ω p q) (hub : h < b.rowScore ω p q)
    (hva : a.Visits v) (hvb : b.Visits v) (hcap : ω ∉ above (pieces S) p q T) :
    ∃ hxy : x ≤ w, 2*h-T < rowValue ω p q hxy := by
  obtain ⟨a,b,rfl⟩ := hva
  obtain ⟨c,d,rfl⟩ := hvb
  have ht : (c.append b).rowScore ω p q ≤ T :=
    le_of_not_gt fun h' => hcap ⟨_, swap_mem a b c d ha hb,h'⟩
  refine ⟨(a.append d).le, lt_of_lt_of_le ?_ ((a.append d).rowScore_le ω p q)⟩
  simp only [Path.rowScore, Path.departure_append] at hua hub ht ⊢
  linarith only [hua,hub,ht]

theorem exchange_lower {a b : Piece} (ha : a ∈ pieces S) (hb : b ∈ pieces S)
    (hua : h < a.score ω p q) (hub : h < b.score ω p q) (hsep : ¬ a.separate b)
    (hcap : ω ∉ above (pieces S) p q T) :
    ∃ hxy : a.start ≤ b.finish, 2*h-T < rowValue ω p q hxy := by
  unfold Piece.separate at hsep
  push Not at hsep
  obtain ⟨v,hva,hvb⟩ := hsep
  exact exchange_at ha hb hua hub hva hvb hcap

def south (u : Site) : Site := (u.1, u.2 - 1)

@[simp] theorem north_south (u : Site) : north (south u) = u := by
  simp [north,south]

/-- Two exterior connections, one at each selected endpoint, suffice.
The two other ends of the original pieces play no role. -/
theorem exchange_connect {a b : Piece} (ha : a ∈ pieces S) (hb : b ∈ pieces S)
    (hua : h < a.score ω p q) (hub : h < b.score ω p q) (hsep : ¬ a.separate b)
    (hcap : ω ∉ above (pieces S) p q T)
    (hl : x ≤ south a.start) (hu : north b.finish ≤ y)
    (hlo : -H ≤ rowValue ω p q hl) (hup : -H ≤ rowValue ω p q hu) :
    ∃ hxy : x ≤ y, 2*h-T-2*H < rowValue ω p q hxy := by
  obtain ⟨hm,hs⟩ := exchange_lower ha hb hua hub hsep hcap
  have h' : north (south a.start) ≤ b.finish := by simpa using hm
  have he : rowValue ω p q h' = rowValue ω p q hm := by simp
  have hc := rowValue_superadditive ω p q hl h'
  rw [he] at hc
  have hb' := rowValue_superadditive ω p q (hl.trans ((step_north _).le.trans h')) hu
  refine ⟨hl.trans ((step_north _).le.trans (h'.trans ((step_north _).le.trans hu))), ?_⟩
  linarith only [hc,hb',hs,hlo,hup]

end LPP.Tube
