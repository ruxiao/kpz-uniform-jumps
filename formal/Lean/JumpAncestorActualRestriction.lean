import JumpAncestorLocality
import JumpAncestorIntegerStationary
import JumpActualWinner

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def restrictNoise (N : ℕ) (ω : AncNoise) (v : Site N) : ℝᵒᵈ :=
  OrderDual.toDual (ω (v.1.val,v.2.val))

theorem restrictNoise_law (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (restrictNoise N) (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
      (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))) := by
  let f : Site N→ℕ×ℤ := fun v=>(v.1.val,v.2.val)
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show (x.1.val,(x.2.val:ℤ))=(y.1.val,(y.2.val:ℤ)) from h)
    exact Prod.ext (Fin.ext h₁) (Fin.ext (by exact_mod_cast h₂))
  exact ⟨Measurable.of_eval fun _=>measurable_pi_apply _,Measure.map_infinitePi_infinitePi_of_inj hf⟩

/-- A finite rectangle is exactly the unrestricted ancestor map in the
interior backward cone, even though rectWeight clamps external indices.
No comparison of different optimizing paths, and no artificial boundary
effect. Additive anchoring of the initial data is irrelevant. -/
theorem actual_winner_restriction (N n x : ℕ) (s : AncState) (b d q : ℝ)
    (hn : n≤x) (hx : x≤N) :
    (winnerOrigin (fun y=>s.1 y-q) (restrictNoise N s.2) b d n x:ℤ)=
      stateAncestor b d n s x := by
  let Z : ℤ→ℝ := fun y=>s.1 y-q
  let ω : ℕ→ℤ→ℝ := fun t y=>s.2 (t,y)
  let P := layerParent (fun y=>Z y) (rectWeight (restrictNoise N s.2)) b d
  have hchain := chainAncestor_invariant P n x n le_rfl
  rw [winningPosition_end] at hchain
  change (winningPosition P n x 0:ℤ)=stateAncestor b d n s x
  rw [←hchain]
  have hc := chainAncestor_cone (fun y=>Z y) (fun y=>Z y)
    (rectWeight (restrictNoise N s.2)) (fun t y=>ω t y) b d n x
    (fun _ _ _=>rfl) (by
      intro u y hu hy hxy
      change s.2 (min u N,(min y N:ℕ))=s.2 (u,y)
      rw [min_eq_left (by omega : u≤N),min_eq_left (by omega : y≤N)])
  change (chainAncestor P n x:ℤ)=_
  unfold P
  rw [hc,intAncestor_nat_agrees Z ω b d n x hn]
  have hs := intAncestor_shift s.1 ω b d q 0 n (x:ℤ)
  simpa [Z,ω,stateAncestor] using hs

#print axioms restrictNoise_law
#print axioms actual_winner_restriction
end KpzJumpAudit.FiniteLPP
