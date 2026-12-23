import JumpSlabRight

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP
theorem slabLeftUnion_comparison (n m : ℕ) (f c : Fin (n+1)) (hfc : f.val≤c.val)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d A u H : ℝ) (hA : 0<A) (hc : endpointNegMean n c μ b d≤A) :
    let M := Measure.infinitePi (fun _ : Site (n+m) => μ)
    M.real (slabLeftUnion n m f b d u) / 2 ≤
    M.real (slabFreeHigh n m b d H) +
      (Measure.infinitePi (fun _ : Site n => μ)).real (farLeftUnion n f b d (u+2*A+H)) := by
  dsimp only
  let M := Measure.infinitePi (fun _ : Site (n+m) => μ)
  let a : Fin (m+1) := 0
  let q : Fin (n+m+1) := ⟨c.val,by omega⟩
  let E := slabLeftUnion n m f b d u
  let B : Set (Site (n+m) → ℝᵒᵈ) := {x | -(2*A)≤endpointScore c (slabEnv n m a x) b d}
  let G := slabFreeHigh n m b d H
  let V := (slabEnv n m a) ⁻¹' farLeftUnion n f b d (u+2*A+H)
  have hmE := slabLeftUnion_measurable n m f b d u
  have hmB : MeasurableSet B := measurableSet_le measurable_const ((endpoint_score_measurable c b d).comp (slabEnv_law n m a μ).measurable)
  have hlE : IsLowerSet E := by
    intro x x' hx hx'
    obtain ⟨s,e,h1,h2,h3,hs⟩ := hx'
    exact ⟨s,e,h1,h2,h3,hs.trans (slabEndpoint_antitone n m s e b d hx)⟩
  have hlB : IsLowerSet B := by
    intro x x' hx hx'
    exact hx'.trans (endpointScore_antitone c b d (fun v => hx (translateSite (n+m) 0 a.val n (by omega) (by omega) v)))
  have hH := harris_lower_realProduct μ hlE hlB hmE hmB
  have hB : (1/2:ℝ)≤ M.real B := by
    let U : Set (Site n → ℝᵒᵈ) := {x | -(2*A)≤endpointScore c x b d}
    have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable c b d)
    change (1/2:ℝ)≤ M.real ((slabEnv n m a) ⁻¹' U)
    rw [(slabEnv_law n m a μ).measureReal_preimage hmU.nullMeasurableSet]
    exact preferred_half_of_mean c μ hμ b d A hA hc
  have hs : E∩B ⊆ G∪V := by
    rintro x ⟨hx,hb⟩
    by_cases hg : x∈G
    · exact Or.inl hg
    obtain ⟨s,e,h1,h2,h3,hscore⟩ := hx
    have has : a.val≤s.val := by simp [a]
    have heq : e.val≤q.val := by dsimp [q];omega
    have hqa : q.val≤a.val+n := by dsimp [a,q];omega
    have hmono := slab_monge n m a s q e has h1 heq hqa x b d
    have hb' : -(2*A)≤slabEndpoint n m a q x b d := by
      rw [slabEndpoint_eq n m a q hqa]
      have h : (⟨q.val-a.val,by omega⟩ : Fin (n+1))=c := Fin.ext (by simp [a,q])
      rw [h];exact hb
    have hh : slabEndpoint n m s q x b d≤freeScore n (slabEnv n m s x) b d :=
      freeScore_ge_endpoint _ _ b d
    have hg' : freeScore n (slabEnv n m s x) b d≤H := le_of_not_gt (fun h => hg ⟨s,h⟩)
    have hgood : -(u+2*A+H)≤slabEndpoint n m a e x b d := by linarith only [hmono,hb',hh,hg',hscore]
    have he : e.val≤a.val+n := heq.trans hqa
    rw [slabEndpoint_eq n m a e he] at hgood
    exact Or.inr ⟨⟨e.val-a.val,by omega⟩,by dsimp [a];omega,hgood⟩
  have h1 : M.real E/2 ≤ M.real (E∩B) := by
    have hh := mul_le_mul_of_nonneg_left hB (measureReal_nonneg (μ := M) (s := E))
    change M.real E*M.real B ≤ M.real (E∩B) at hH
    linarith only [hh.trans hH]
  have h2 := (measureReal_mono (μ := M) hs).trans (measureReal_union_le ..)
  have h3 : M.real V = (Measure.infinitePi (fun _ : Site n => μ)).real (farLeftUnion n f b d (u+2*A+H)) :=
    (slabEnv_law n m a μ).measureReal_preimage (farLeftUnion_measurable n f b d (u+2*A+H)).nullMeasurableSet
  change M.real E/2 ≤ M.real G+_
  linarith only [h1,h2,h3]

#print axioms slabLeftUnion_comparison
end KpzJumpAudit.FiniteLPP
