import JumpMeasurableOptimizer
import JumpBoundaryPredictable

noncomputable section
open Classical MeasureTheory Set LPP
namespace KpzJumpAudit

def firstCommon (r u : ℤ) : ℤ := max 0 (r-u)
def rightSource (r u : ℤ) : Site := (r,-u)

def antidiagScore (ω : Site→ℝ) (p : ℝ) (a : Site) (t : ℤ) : ℤ→Score :=
  fun x=>pricedPathScore ω p a (site x t)

def frontierCore (ω : Site→ℝ) (p : ℝ) (r u : ℤ) (n : ℕ) : ℤ :=
  let t := firstCommon r u
  evolveBoundary (antidiagScore ω 0 0 t) (antidiagScore ω p (rightSource r u) t)
    (fun k x=>ω (site x (t+k))) r n

def actualFrontier (ω : Site→ℝ) (p : ℝ) (r u t : ℤ) : ℤ :=
  frontierCore ω p r u (t-firstCommon r u).toNat

theorem evolve_eq_actual (ω : Site→ℝ) (p : ℝ) (a : Site) (t : ℤ)
    (h : layer a≤t) (n : ℕ) :
    evolveScores (antidiagScore ω p a t) (fun k x=>ω (site x (t+k))) n =
      antidiagScore ω p a (t+n) := by
  induction n with
  | zero => simp [evolveScores]
  | succ n ih =>
    rw [evolveScores,ih]
    have hl : layer a≤t+n := by omega
    have he : t+(↑(n+1):ℤ)=t+n+1 := by omega
    rw [he]
    exact (priced_antidiag_bellman ω p a (t+n) hl).symm

theorem core_layer_ge_sources (r u : ℤ) :
    layer (0:Site)≤firstCommon r u ∧ layer (rightSource r u)≤firstCommon r u := by
  simp only [firstCommon,rightSource,layer,Prod.fst_zero,Prod.snd_zero,zero_add,sub_eq_add_neg,
    le_max_iff]
  constructor
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl

theorem actual_early_separation (ω : Site→ℝ) (p : ℝ) (r u t : ℤ)
    (hr : 0<r) (hu : 0<u) (ht : t≤firstCommon r u) :
    ColorBoundary (antidiagScore ω 0 0 t) (antidiagScore ω p (rightSource r u) t) r := by
  apply separated_support_boundary
  · intro x hx
    have hmax := (first_common_layer_separated r u hr hu (firstCommon r u) rfl).1
    have hno : ¬(0:Site)≤site x t := by
      intro H
      have hh := H.2
      change 0≤t-x at hh
      omega
    simp [antidiagScore,pricedPathScore,hno]
  · intro x hx
    have hno : ¬rightSource r u≤site x t := by
      intro H
      have hh := H.1
      change r≤x at hh
      omega
    simp [antidiagScore,pricedPathScore,hno]

theorem frontierCore_valid (ω : Site→ℝ) (p : ℝ) (r u : ℤ) (hr : 0<r) (hu : 0<u) (n : ℕ) :
    ColorBoundary (antidiagScore ω 0 0 (firstCommon r u+n))
      (antidiagScore ω p (rightSource r u) (firstCommon r u+n)) (frontierCore ω p r u n) := by
  unfold frontierCore
  let t := firstCommon r u
  have h := core_layer_ge_sources r u
  have H := evolveBoundary_valid (antidiagScore ω 0 0 t) (antidiagScore ω p (rightSource r u) t)
    (fun k x=>ω (site x (t+k))) r (actual_early_separation ω p r u t hr hu le_rfl) n
  rw [evolve_eq_actual ω 0 0 t h.1,evolve_eq_actual ω p (rightSource r u) t h.2] at H
  exact H

theorem actualFrontier_valid (ω : Site→ℝ) (p : ℝ) (r u t : ℤ) (hr : 0<r) (hu : 0<u) :
    ColorBoundary (antidiagScore ω 0 0 t)
      (antidiagScore ω p (rightSource r u) t) (actualFrontier ω p r u t) := by
  by_cases h : firstCommon r u≤t
  · have he : firstCommon r u+((t-firstCommon r u).toNat:ℤ)=t := by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]; omega
    have H := frontierCore_valid ω p r u hr hu (t-firstCommon r u).toNat
    rw [he] at H
    exact H
  · have he : (t-firstCommon r u).toNat=0 := Int.toNat_eq_zero.mpr (by omega)
    unfold actualFrontier
    rw [he]
    exact actual_early_separation ω p r u t hr hu (by omega)

theorem actualFrontier_monotone (ω : Site→ℝ) (p : ℝ) (r u : ℤ) :
    Monotone (actualFrontier ω p r u) := by
  unfold actualFrontier frontierCore
  exact (evolveBoundary_monotone _ _ _ _).comp (fun _ _ h=>Int.toNat_le_toNat (by omega))

theorem frontierCore_rec (ω : Site→ℝ) (p : ℝ) (r u : ℤ) (n : ℕ) :
    frontierCore ω p r u (n+1) =
      let t := firstCommon r u+(↑(n+1):ℤ)
      let b := frontierCore ω p r u n
      if antidiagScore ω 0 0 t b < antidiagScore ω p (rightSource r u) t b then b else b+1 := by
  unfold frontierCore
  rw [evolveBoundary,boundaryNext]
  have h := core_layer_ge_sources r u
  rw [evolve_eq_actual ω 0 0 _ h.1,evolve_eq_actual ω p _ _ h.2]
  have he : firstCommon r u+(↑(n+1):ℤ)=firstCommon r u+n+1 := by omega
  simp only [he]
  let t := firstCommon r u+n
  have ha : layer (0:Site)≤t := by dsimp [t]; omega
  have hc : layer (rightSource r u)≤t := by dsimp [t]; omega
  have hA : antidiagScore ω 0 0 (t+1)=departureStep (fun x=>ω (site x t)) (antidiagScore ω 0 0 t) :=
    priced_antidiag_bellman ω 0 0 t ha
  have hC : antidiagScore ω p (rightSource r u) (t+1)=
      departureStep (fun x=>ω (site x t)) (antidiagScore ω p (rightSource r u) t) :=
    priced_antidiag_bellman ω p (rightSource r u) t hc
  rw [←hA,←hC]

theorem actualFrontier_inc (ω : Site→ℝ) (p : ℝ) (r u t : ℤ) :
    actualFrontier ω p r u (t+1)≤actualFrontier ω p r u t+1 := by
  by_cases h : firstCommon r u≤t
  · have he : (t+1-firstCommon r u).toNat=(t-firstCommon r u).toNat+1 := by omega
    unfold actualFrontier frontierCore
    rw [he]
    exact (evolveBoundary_increments _ _ _ _ _).2
  · have he : (t+1-firstCommon r u).toNat=0 := by omega
    have hm : (t-firstCommon r u).toNat=0 := by omega
    simp [actualFrontier,he,hm]

/-- The two-source competition needs only the union of the two
reachable cones on earlier departure layers. -/
theorem pricedPathScore_congr_rectangle (ω η : Site→ℝ) (p : ℝ) (a b : Site)
    (h : ∀ v,a≤v→v≤b→layer v<layer b→ω v=η v) :
    pricedPathScore ω p a b=pricedPathScore η p a b := by
  by_cases hr : a≤b
  · obtain ⟨π,hπ⟩ := priced_score_eq_path ω p hr
    obtain ⟨σ,hσ⟩ := priced_score_eq_path η p hr
    apply le_antisymm
    · rw [hπ,departure_eq_of_rectangle π ω η h]
      exact priced_path_le_score η p π
    · rw [hσ,←departure_eq_of_rectangle σ ω η h]
      exact priced_path_le_score ω p σ
  · simp [pricedPathScore,hr]

theorem frontierCore_congr_earlier (ω η : Site→ℝ) (p : ℝ) (r u : ℤ) (n : ℕ)
    (h : ∀ v, ((0:Site)≤v ∨ rightSource r u≤v) → layer v<firstCommon r u+n → ω v=η v) :
    frontierCore ω p r u n=frontierCore η p r u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi := ih (fun v hv ht=>h v hv (by omega))
    rw [frontierCore_rec ω,frontierCore_rec η]
    simp only [hi,antidiagScore]
    rw [pricedPathScore_congr_rectangle ω η 0 0 _ (fun v hv _ ht=>h v (Or.inl hv) (by simpa using ht)),
        pricedPathScore_congr_rectangle ω η p (rightSource r u) _ (fun v hv _ ht=>h v (Or.inr hv) (by simpa using ht))]
    rfl

theorem actualFrontier_congr_earlier (ω η : Site→ℝ) (p : ℝ) (r u t : ℤ)
    (h : ∀ v, ((0:Site)≤v ∨ rightSource r u≤v) → layer v<t → ω v=η v) :
    actualFrontier ω p r u t=actualFrontier η p r u t := by
  by_cases ht : firstCommon r u≤t
  · apply frontierCore_congr_earlier
    intro v hv hlt
    exact h v hv (by omega)
  · simp [actualFrontier,show (t-firstCommon r u).toNat=0 by omega,frontierCore,evolveBoundary]

#print axioms actualFrontier_valid
#print axioms actualFrontier_congr_earlier
end KpzJumpAudit
