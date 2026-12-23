import JumpSlabMonge

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem timeBand_eq_Icc (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 1 ≤ K) :
    ∃ l r : ℕ, l ≤ r ∧ r ≤ n ∧ timeBand n μ b d K = Finset.Icc l r ∧
      timeWidth n μ b d K = r-l+1 := by
  classical
  let U := timeBand n μ b d K
  have hne : U.Nonempty := ⟨_,preferred_in_band n μ hμ b d K hK⟩
  let l := U.min' hne
  let r := U.max' hne
  have hl : l∈U := Finset.min'_mem _ _
  have hr : r∈U := Finset.max'_mem _ _
  have hlr : l≤r := Finset.min'_le U r hr
  have hrn : r≤n := ((mem_timeBand_iff n μ b d K r).mp hr).1
  have he : U = Finset.Icc l r := by
    ext j
    rw [Finset.mem_Icc]
    constructor
    · intro hj
      exact ⟨Finset.min'_le U j hj,Finset.le_max' U j hj⟩
    · intro hj
      exact timeBand_interval n μ hμ b d K hj.1 hj.2 hl hr
  refine ⟨l,r,hlr,hrn,he,?_⟩
  unfold timeWidth
  change U.card = _
  rw [he,Nat.card_Icc]
  omega

def slabFreeHigh (n m : ℕ) (b d H : ℝ) : Set (Site (n+m) → ℝᵒᵈ) :=
  {x | ∃ s : Fin (m+1), H < freeScore n (slabEnv n m s x) b d}

theorem slabFreeHigh_measurable (n m : ℕ) (b d H : ℝ) :
    MeasurableSet (slabFreeHigh n m b d H) := by
  classical
  have he : slabFreeHigh n m b d H = ⋃ s : Fin (m+1), {x | H < freeScore n (slabEnv n m s x) b d} := by
    ext x; simp [slabFreeHigh]
  rw [he]
  exact MeasurableSet.iUnion fun s =>
    measurableSet_lt measurable_const ((freeScore_measurable n b d).comp (Measurable.of_eval fun _ => measurable_pi_apply _))

/-- Re-index the actual full-width start interval. The two environments
are restrictions of a single larger iid array; no artificial
independence of overlapping path values is used. -/
theorem slabFreeHigh_probability (n m : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K z : ℝ) (hK : 3 ≤ K) (hz : 4*(K+1) ≤ z)
    (hfree : ∀ h, freeMean h μ b d ≤ 0)
    (hm : m+1≤timeWidth n μ b d K) :
    (Measure.infinitePi (fun _ : Site (n+m) => μ)).real
      (slabFreeHigh n m b d (z*timeScale n μ b d)) ≤ 8/z := by
  obtain ⟨l,r,hlr,hrn,he,hW⟩ := timeBand_eq_Icc n μ hμ b d K (by linarith)
  have hlm : l+m≤r := by omega
  have hmn : m≤n := by omega
  let N := n+n+n+n
  let H := z*timeScale n μ b d
  let X (x : Site N → ℝᵒᵈ) (v : Site (n+m)) :=
    x (translateSite N n l (n+m) (by omega) (by omega) v)
  let Y (x : Site N → ℝᵒᵈ) (v : Site (n+n)) :=
    x (translateSite N 0 0 (n+n) (by omega) (by omega) v)
  let M := Measure.infinitePi (fun _ : Site N => μ)
  have hX : MeasurePreserving X M (Measure.infinitePi (fun _ : Site (n+m) => μ)) :=
    translated_law μ N n l (n+m) (by omega) (by omega)
  have hY : MeasurePreserving Y M (Measure.infinitePi (fun _ : Site (n+n) => μ)) :=
    translated_law μ N 0 0 (n+n) (by omega) (by omega)
  have hmA := slabFreeHigh_measurable n m b d H
  have hmB : MeasurableSet (bandHigh n μ b d K H) := by
    have hh : bandHigh n μ b d K H = ⋃ s : Fin (n+1), ⋃ (_ : s.val∈timeBand n μ b d K),
        {x | H < freeScore n (fun v => x (translateSite (n+n) n s.val n (by omega) (by omega) v)) b d} := by
      ext x; simp [bandHigh]
    rw [hh]
    exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const ((freeScore_measurable n b d).comp (Measurable.of_eval fun _ => measurable_pi_apply _))
  have hsub : X ⁻¹' slabFreeHigh n m b d H ⊆ Y ⁻¹' bandHigh n μ b d K H := by
    intro x hx
    obtain ⟨s,hs⟩ := hx
    let j : Fin (n+1) := ⟨l+s.val,by omega⟩
    have hj : j.val∈timeBand n μ b d K := by
      rw [he,Finset.mem_Icc]
      dsimp [j];omega
    refine ⟨j,hj,?_⟩
    have henv : slabEnv n m s (X x) = fun v =>
        Y x (translateSite (n+n) n j.val n (by omega) (by omega) v) := by
      funext v
      change x (translateSite N n l (n+m) _ _ (translateSite (n+m) 0 s.val n _ _ v)) =
        x (translateSite N 0 0 (n+n) _ _ (translateSite (n+n) n j.val n _ _ v))
      congr 1
      apply Prod.ext <;> apply Fin.ext <;> simp [translateSite,j] <;> omega
    rwa [← henv]
  have hprob := measureReal_mono (μ := M) hsub
  rw [hX.measureReal_preimage hmA.nullMeasurableSet,hY.measureReal_preimage hmB.nullMeasurableSet] at hprob
  exact hprob.trans (bandHigh_probability n μ hμ b d K z hK hz hfree)

#print axioms slabFreeHigh_probability
end KpzJumpAudit.FiniteLPP
