import JumpSlabLeft

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Cover any longer consecutive starting interval by k true-width
windows, in the same environment. The union bound costs k, never
the number W of lattice sites in a window. -/
theorem slabFreeHigh_cover_probability (n m k : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K z : ℝ) (hK : 3 ≤ K) (hz : 4*(K+1) ≤ z)
    (hfree : ∀ h, freeMean h μ b d ≤ 0)
    (hm : m+1≤k*timeWidth n μ b d K) :
    (Measure.infinitePi (fun _ : Site (n+m) => μ)).real
      (slabFreeHigh n m b d (z*timeScale n μ b d)) ≤ k*(8/z) := by
  let W := timeWidth n μ b d K
  change m+1≤k*W at hm
  have hW : 0<W := timeWidth_pos n μ hμ b d K (by linarith)
  let R := k*W-1
  have hR : m≤R := by dsimp [R];omega
  have hRW : R+1=k*W := by dsimp [R];omega
  have hw : W-1+1=W := by omega
  let H := z*timeScale n μ b d
  let M := Measure.infinitePi (fun _ : Site (n+R) => μ)
  let X (x : Site (n+R) → ℝᵒᵈ) (v : Site (n+m)) :=
    x (translateSite (n+R) 0 0 (n+m) (by omega) (by omega) v)
  have hk (j : Fin k) : j.val*W+(W-1)≤R := by
    have hh := Nat.mul_le_mul_right W j.isLt
    rw [Nat.succ_mul] at hh
    omega
  let Y (j : Fin k) (x : Site (n+R) → ℝᵒᵈ) (v : Site (n+(W-1))) :=
    x (translateSite (n+R) 0 (j.val*W) (n+(W-1)) (by have := hk j;omega) (by have := hk j;omega) v)
  have hX : MeasurePreserving X M (Measure.infinitePi (fun _ : Site (n+m) => μ)) :=
    translated_law μ (n+R) 0 0 (n+m) (by omega) (by omega)
  have hY (j : Fin k) : MeasurePreserving (Y j) M (Measure.infinitePi (fun _ : Site (n+(W-1)) => μ)) :=
    translated_law μ (n+R) 0 (j.val*W) (n+(W-1)) (by have := hk j;omega) (by have := hk j;omega)
  have hsub : X ⁻¹' slabFreeHigh n m b d H ⊆ ⋃ j, Y j ⁻¹' slabFreeHigh n (W-1) b d H := by
    intro x hx
    obtain ⟨s,hs⟩ := hx
    have hj : s.val/W < k := (Nat.div_lt_iff_lt_mul hW).mpr (by omega)
    let j : Fin k := ⟨s.val/W,hj⟩
    let a : Fin (W-1+1) := ⟨s.val%W,by rw [hw];exact Nat.mod_lt _ hW⟩
    have hdecomp : j.val*W+a.val=s.val := by
      dsimp [j,a]
      have h := Nat.div_add_mod s.val W
      rw [Nat.mul_comm] at h
      exact h
    apply mem_iUnion.mpr
    refine ⟨j,a,?_⟩
    have henv : slabEnv n m s (X x) = slabEnv n (W-1) a (Y j x) := by
      funext v
      change x (translateSite (n+R) 0 0 (n+m) _ _ (translateSite (n+m) 0 s.val n _ _ v)) =
        x (translateSite (n+R) 0 (j.val*W) (n+(W-1)) _ _ (translateSite (n+(W-1)) 0 a.val n _ _ v))
      congr 1
      apply Prod.ext <;> apply Fin.ext <;> simp [translateSite] <;> omega
    rwa [← henv]
  have hbound := (measureReal_mono (μ := M) hsub).trans (measureReal_iUnion_fintype_le (fun j => Y j ⁻¹' slabFreeHigh n (W-1) b d H))
  rw [hX.measureReal_preimage (slabFreeHigh_measurable n m b d H).nullMeasurableSet] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ ∑ _j : Fin k, (8/z:ℝ) := Finset.sum_le_sum fun j _ => by
      rw [(hY j).measureReal_preimage (slabFreeHigh_measurable n (W-1) b d H).nullMeasurableSet]
      exact slabFreeHigh_probability n (W-1) μ hμ b d K z hK hz hfree (by rw [hw])
    _ = k*(8/z) := by simp

#print axioms slabFreeHigh_cover_probability
end KpzJumpAudit.FiniteLPP
