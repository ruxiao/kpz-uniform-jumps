import JumpFrontierMeasurable
import JumpCompetitionRead

noncomputable section
open Classical MeasureTheory Set LPP
namespace KpzJumpAudit
variable {N M : ℕ}

/-- Natural read time is lattice layer plus u; the right source
may start before layer zero, and its pre-common-layer weights are read. -/
def paddedEnvironment (G : ReadGrid N M) (u : ℤ) (z : Fin N→ℝ) (v : Site) : ℝ :=
  readWeights G z (layer v+u).toNat v.1

def paddedFrontier (G : ReadGrid N M) (p : ℝ) (r u : ℤ) (z : Fin N→ℝ) (n : ℤ) : ℤ :=
  actualFrontier (paddedEnvironment G u z) p r u (n-u)

def actualGridChoice (G : ReadGrid N M) (p : ℝ) (r u : ℤ)
    (k : Fin M) (z : Fin N→ℝ) : Fin N :=
  if paddedFrontier G p r u z (G.site k).1 ≤ (G.site k).2 then G.rightIndex k else G.leftIndex k

theorem paddedFrontier_measurable (G : ReadGrid N M) (p : ℝ) (r u n : ℤ) :
    Measurable (fun z=>paddedFrontier G p r u z n) :=
  actualFrontier_measurable (paddedEnvironment G u) (fun v=>readWeights_measurable G _ _) p r u (n-u)

theorem paddedFrontier_monotone (G : ReadGrid N M) (p : ℝ) (r u : ℤ) (z : Fin N→ℝ) :
    Monotone (paddedFrontier G p r u z) :=
  (actualFrontier_monotone _ p r u).comp (fun _ _ h=>by omega)

theorem paddedFrontier_inc (G : ReadGrid N M) (p : ℝ) (r u : ℤ) (z : Fin N→ℝ) (n : ℤ) :
    paddedFrontier G p r u z (n+1)≤paddedFrontier G p r u z n+1 := by
  unfold paddedFrontier
  rw [show n+1-u=n-u+1 by omega]
  exact actualFrontier_inc _ _ _ _ _

theorem actualGridChoice_addr (G : ReadGrid N M) (p : ℝ) (r u : ℤ)
    (k : Fin M) (z : Fin N→ℝ) :
    G.raw (actualGridChoice G p r u k z)=readShift (paddedFrontier G p r u z)
      ((G.site k).1,(G.site k).2) := by
  unfold actualGridChoice readShift
  split
  · exact G.rightAddr k
  · exact G.leftAddr k

theorem paddedFrontier_prefix (G : ReadGrid N M) (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (k : Fin M)
    (z z' : Fin N→ℝ) (h : ∀ i : Fin N,i.val<k.val→z i=z' i) :
    paddedFrontier G p r u z (G.site k).1=paddedFrontier G p r u z' (G.site k).1 := by
  apply actualFrontier_congr_earlier
  intro v hv hlt
  have hh : (layer v+u).toNat<(G.site k).1 := by
    have hn : 0≤layer v+u := by
      rcases hv with hv|hv
      · have hlo := layer_mono hv
        change 0≤layer v at hlo
        omega
      · have hlo := layer_mono hv
        change r+-u≤layer v at hlo
        omega
    omega
  exact congrFun (readWeights_prefix G z z' k h _ hh) v.1

def actualCompetitionSelector (G : ReadGrid N M) (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) :
    PartialSelector N M ℝ where
  bound := G.bound
  desired := actualGridChoice G p r u
  measurable k := by
    unfold actualGridChoice
    exact Measurable.ite (measurableSet_le (paddedFrontier_measurable G p r u _) measurable_const)
      measurable_const measurable_const
  depends_prefix k z z' h := by
    unfold actualGridChoice
    rw [paddedFrontier_prefix G p r u hr hu k z z' h]
  distinct z := by
    intro i j h
    have H := congrArg G.raw h
    rw [actualGridChoice_addr,actualGridChoice_addr] at H
    have he := readShift_injective _ (paddedFrontier_monotone G p r u z) H
    apply G.inj
    apply Prod.ext
    · have hh : ((G.site i).1:ℤ)=((G.site j).1:ℤ) := congrArg (fun a : TimeSite=>a.1) he
      exact_mod_cast hh
    · exact congrArg (fun a : TimeSite=>a.2) he

/-- The finite adaptive output is an actual iid field presentation
for the two shifted sources, without deterministic initial scores
at their first common time. Earlier departures are included. -/
theorem actual_competition_reveal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G : ReadGrid N M) (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) :
    ∃ F : (Fin N→ℝ)→(Fin N→ℝ),
      MeasurePreserving F (Measure.pi fun _ : Fin N=>μ) (Measure.pi fun _ : Fin N=>μ) ∧
      ∀ ω (k : Fin M), readWeights G (F ω) (G.site k).1 (G.site k).2 =
        ω (actualGridChoice G p r u k (F ω)) := by
  let D := actualCompetitionSelector G p r u hr hu
  let F := adaptiveShuffle (originalPrefixChoice (extendPartial D)) N
  refine ⟨F,partial_reveal_preserving μ D,?_⟩
  intro ω k
  rw [readWeights_at_site]
  exact partial_reveal_spec D ω k

#print axioms actual_competition_reveal
end KpzJumpAudit
