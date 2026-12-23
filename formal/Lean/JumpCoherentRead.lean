import JumpSquareReadGrid
import LPP.LowerTail.DoubleSplit

noncomputable section
open Classical MeasureTheory Set LPP LPP.LowerTail
namespace KpzJumpAudit

def rawSite {N M : ℕ} (G : ReadGrid N M) (u : ℤ) (k : Fin N) : Site :=
  site (G.raw k).2 ((G.raw k).1-u)

theorem rawSite_inj {N M : ℕ} (G : ReadGrid N M) (u : ℤ) : Function.Injective (rawSite G u) := by
  intro i j he
  apply G.rawInj
  have h2 := congrArg Prod.fst he
  have h1 := congrArg layer he
  change layer (site (G.raw i).2 ((G.raw i).1-u))=layer (site (G.raw j).2 ((G.raw j).1-u)) at h1
  rw [layer_site,layer_site] at h1
  change (G.raw i).2=(G.raw j).2 at h2
  exact Prod.ext (by omega) h2

def rawProjection {N M : ℕ} (G : ReadGrid N M) (u : ℤ) (ω : Site→ℝ) (k : Fin N) : ℝ :=
  ω (rawSite G u k)

theorem rawProjection_preserving {N M : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G : ReadGrid N M) (u : ℤ) :
    MeasurePreserving (rawProjection G u) (iid μ) (Measure.pi fun _ : Fin N=>μ) := by
  rw [←Measure.infinitePi_eq_pi]
  exact ⟨Measurable.of_eval (fun _=>measurable_pi_apply _),
    Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : Site=>μ) (rawSite_inj G u)⟩

def actualOutput {N M : ℕ} (G : ReadGrid N M) (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (ω : Site→ℝ) : Fin N→ℝ :=
  adaptiveShuffle (originalPrefixChoice (extendPartial (actualCompetitionSelector G p r u hr hu))) N
    (rawProjection G u ω)

theorem actualOutput_preserving {N M : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G : ReadGrid N M) (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) :
    MeasurePreserving (actualOutput G p r u hr hu) (iid μ) (Measure.pi fun _ : Fin N=>μ) :=
  (partial_reveal_preserving μ (actualCompetitionSelector G p r u hr hu)).comp
    (rawProjection_preserving μ G u)

def finiteCompetitionField (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (T : ℕ)
    (ω : Site→ℝ) : Site→ℝ :=
  paddedEnvironment (squareReadGrid T) u (actualOutput (squareReadGrid T) p r u hr hu ω)

theorem reachable_time_nonneg (r u : ℤ) (hr : 0≤r) (hu : 0≤u) {v : Site}
    (hv : (0:Site)≤v ∨ rightSource r u≤v) : 0≤layer v+u := by
  rcases hv with hv|hv
  · have h := layer_mono hv
    change 0≤layer v at h
    omega
  · have h := layer_mono hv
    change r+-u≤layer v at h
    omega

theorem finiteCompetitionField_read (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (T : ℕ)
    (ω : Site→ℝ) (v : Site) (hv : (0:Site)≤v ∨ rightSource r u≤v) (ht : layer v+u<T) :
    let W := finiteCompetitionField p r u hr hu T ω
    W v=if v.1 < actualFrontier W p r u (layer v) then ω v else ω (v-(0,1)) := by
  let G := squareReadGrid T
  let out := actualOutput G p r u hr hu ω
  obtain ⟨k,hk⟩ := reachable_cone_in_square r u hr hu T v hv ht
  have hl : (((G.site k).1:ℕ):ℤ)-u=layer v := by
    rw [show (G.site k).1=(layer v+u).toNat from congrArg Prod.fst hk,
      Int.toNat_of_nonneg (reachable_time_nonneg r u hr hu hv)]
    omega
  have hx : (G.site k).2=v.1 := congrArg Prod.snd hk
  have H := partial_reveal_spec (actualCompetitionSelector G p r u hr hu) (rawProjection G u ω) k
  change out ⟨k.val,lt_of_lt_of_le k.isLt G.bound⟩=
    ω (rawSite G u (actualGridChoice G p r u k out)) at H
  let W := paddedEnvironment G u out
  change W v=_
  have he : W v=readWeights G out (G.site k).1 (G.site k).2 := by
    unfold W paddedEnvironment
    rw [show G.site k=((layer v+u).toNat,v.1) from hk]
  rw [he,readWeights_at_site,H]
  change ω (site ((G.raw (actualGridChoice G p r u k out)).2)
    ((G.raw (actualGridChoice G p r u k out)).1-u))=_
  rw [actualGridChoice_addr]
  unfold readShift paddedFrontier
  change ω (site _ _) = if v.1<actualFrontier W p r u (layer v) then _ else _
  rw [hx,hl]
  by_cases h : v.1<actualFrontier W p r u (layer v)
  · have h' : ¬actualFrontier (paddedEnvironment G u out) p r u (layer v)≤v.1 := not_le_of_gt h
    simp [h,h',hl,site_layer]
  · have hs : site v.1 (((G.site k).1:ℤ)-1-u)=v-(0,1) := by
      have hh : (((G.site k).1:ℤ)-1-u)=layer v-1 := by omega
      rw [hh]
      ext <;> simp [site,layer] <;> omega
    have h' : actualFrontier (paddedEnvironment G u out) p r u (layer v)≤v.1 := le_of_not_gt h
    simp [h,h',hs]

/-- Couplings from different finite square horizons use the identical
original field and give identical revealed weights on their common
reachable cone. No separate fixed-price coupling for each terminal. -/
theorem finiteCompetitionField_coherent (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (T S : ℕ) (ω : Site→ℝ) (v : Site) (hv : (0:Site)≤v ∨ rightSource r u≤v)
    (hT : layer v+u<T) (hS : layer v+u<S) :
    finiteCompetitionField p r u hr hu T ω v=finiteCompetitionField p r u hr hu S ω v := by
  let W := finiteCompetitionField p r u hr hu T ω
  let V := finiteCompetitionField p r u hr hu S ω
  let n := (layer v+u).toNat
  have hN : (n:ℤ)=layer v+u := Int.toNat_of_nonneg (reachable_time_nonneg r u hr hu hv)
  have step : ∀ m : ℕ, ∀ j : Site, ((0:Site)≤j ∨ rightSource r u≤j) →
      layer j+u=m → m<T → m<S → W j=V j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj he hmT hmS
      have hWT := finiteCompetitionField_read p r u hr hu T ω j hj (by omega)
      have hVS := finiteCompetitionField_read p r u hr hu S ω j hj (by omega)
      have H := actualFrontier_congr_earlier W V p r u (layer j) (by
        intro k hk hlt
        let l := (layer k+u).toNat
        have hl : (l:ℤ)=layer k+u := Int.toNat_of_nonneg (reachable_time_nonneg r u hr hu hk)
        exact ih l (by omega) k hk (by omega) (by omega) (by omega))
      change W j=_ at hWT
      change V j=_ at hVS
      rw [hWT,hVS]
      change (if j.1<actualFrontier W p r u (layer j) then _ else _)=
        (if j.1<actualFrontier V p r u (layer j) then _ else _)
      rw [H]
  exact step n v hv hN.symm (by omega) (by omega)

#print axioms rawProjection_preserving
#print axioms finiteCompetitionField_coherent
end KpzJumpAudit
