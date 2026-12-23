import JumpTerminalFamily
import JumpPathBridgeReverse
import LPP.Layer.SpatialTurn

noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem reflectedAt_reachable (t h j e : ℕ) (hj : e≤ j) (he : e≤ h) :
    reflectedAt (t+h) j≤reflectedAt t (j-e) := by
  constructor <;> simp [reflectedAt] <;> omega

/-- The finite antidiagonal arrival maximum corresponds exactly to the
upstream departure passage under the same reflected weights. -/
theorem terminal_score_eq_passage {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (p q : ℝ) (s : State) (y : Fin (h+1)) :
    Seg.score (terminalSeg N t h j ht hj hpad y) (fromStationary N s) q (p-q)=
      LPP.passage (weights s) (reflectedAt_reachable t h j y.val (by omega) (by omega))-
        q*(h:ℝ)-(p-q)*y.val := by
  let a := terminalSeg N t h j ht hj hpad y
  let z := -reflectedAt t (j-y.val)
  let ω := LPP.translate z (LPP.LowerTail.halfTurn 0 (weights s))
  have henv : Seg.env a (fromStationary N s) = latticeRead h ω := by
    funext v
    change OrderDual.toDual (weights s (reversedSite (translateSite N t (j-y.val) h _ _ v)))=
      OrderDual.toDual (ω (latticeSite v))
    congr 1
    change weights s (reversedSite (translateSite N t (j-y.val) h _ _ v))=
      weights s (0-(latticeSite v+z))
    congr 1
    apply Prod.ext <;> simp [reversedSite,translateSite,latticeSite,LPP.site,z,reflectedAt] <;> ring
  have H := endpointScore_eq_upstream h y ω q (p-q)
  change endpointScore y (Seg.env a (fromStationary N s)) q (p-q)=_
  rw [henv,H]
  have hnon := latticeEndpoint_nonneg h y
  have he1 : (0:LPP.Site)+z=z := zero_add _
  have he2 : latticeEndpoint h y+z = -reflectedAt (t+h) j := by
    apply Prod.ext <;> simp [latticeEndpoint,LPP.site,z,reflectedAt] <;> omega
  have hPass : LPP.arrival ω hnon=
      LPP.arrival (LPP.LowerTail.halfTurn 0 (weights s)) (add_le_add hnon (le_refl z)) := by
    rw [LPP.arrival_eq_passage,LPP.arrival_eq_passage]
    unfold ω
    rw [LPP.passage_translate]
    rfl
  rw [hPass,LPP.Layer.arrival_halfTurn]
  have hEq : - (latticeEndpoint h y+z)=reflectedAt (t+h) j := by rw [he2,neg_neg]
  have hEq' : - ((0:LPP.Site)+z)=reflectedAt t (j-y.val) := by rw [he1];simp [z]
  have hcast : ∀ {x y x' y' : LPP.Site} (hx : x=x') (hy : y=y') (hxy : x≤y) (hxy' : x'≤y'),
      LPP.passage (weights s) hxy = LPP.passage (weights s) hxy' := by
    intro x y x' y' hx hy h1 h2
    subst x';subst y';rfl
  rw [hcast hEq hEq' _ (reflectedAt_reachable t h j y.val (by omega) (by omega))]

#print axioms terminal_score_eq_passage
end KpzJumpAudit.FiniteLPP
