import JumpAllPairsL1
import LPP.Layer.SpatialTurn
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open MeasureTheory Set Filter Topology Real LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
open scoped BigOperators
namespace KpzJumpAudit

theorem halfTurn_departure (ω : Environment) (t x y : Site) (h : x≤y) :
    passage (halfTurn t ω) (show t-y≤t-x from sub_le_sub_left h t)=arrival ω h := by
  let h' : t-y≤t-x := sub_le_sub_left h t
  apply le_antisymm
  · obtain ⟨pa,hpa⟩ := exists_geodesic (halfTurn t ω) h'
    obtain ⟨pb,hpb⟩ := reverse_departure t (halfTurn t ω) pa
    have hω : halfTurn t (halfTurn t ω)=ω := by funext u;simp [halfTurn]
    -- The reverse path exchanges departure and arrival, so use the
    -- arrival score of rho, not merely its departure score.
    have H := pb.arrival_le ω
    rw [Path.arrival_eq_departure,←hω,hpb,hω,Path.arrival_eq_departure,hpa] at H
    simpa [halfTurn] using H
  · obtain ⟨pa,hpa⟩ := exists_arrival_geodesic ω h
    obtain ⟨pb,hpb⟩ := reverse_departure t ω pa
    exact hpa ▸ hpb ▸ pb.departure_le _

theorem halfTurn_arrival_general (ω : Environment) (t x y : Site) (h : x≤y) :
    arrival (halfTurn t ω) (show t-y≤t-x from sub_le_sub_left h t)=passage ω h := by
  obtain ⟨pa,hpa⟩ := exists_geodesic ω h
  have H : halfTurn t (halfTurn t ω)=ω := by funext u;simp [halfTurn]
  have K := halfTurn_departure (halfTurn t ω) t (t-y) (t-x) (sub_le_sub_left h t)
  rw [H] at K
  -- Use a dependent simplification of both reversed endpoints.
  simpa only [sub_sub_cancel] using K.symm

/-- The finite endpoint difference in departure convention and its
half-turn representation, including the actual endpoint weight correction. -/
theorem terminal_difference_exact (ω : Environment) (a z : Site)
    (h : a≤z-(0,1)) :
    passageTo ω a z-passageTo ω a (z-(0,1)) =
      passageTo (halfTurn z ω) 0 (z-a)-passageTo (halfTurn z ω) (0,1) (z-a)+
        halfTurn z ω (0,1)-halfTurn z ω 0 := by
  have he : z-(0,1)≤z := by
    change z-((0,1):Site)≤z
    exact sub_le_self _ (by simp [Prod.le_def])
  have hz := h.trans he
  have H1 := halfTurn_arrival_general ω z a z hz
  have H2 := halfTurn_arrival_general ω z a (z-(0,1)) h
  have e1 : z-z=0 := sub_self _
  have e2 : z-(z-(0,1))=(0,1) := sub_sub_cancel _ _
  -- preserve dependent reachability via passageTo wrappers before simplification
  have HA : passageTo (halfTurn z ω) (z-z) (z-a)+halfTurn z ω (z-a)-halfTurn z ω (z-z) =
      passageTo ω a z := by
    rw [passageTo,dite_eq_left (sub_le_sub_left hz z),passageTo,dite_eq_left hz,←arrival_eq_passage]
    exact H1
  have HB : passageTo (halfTurn z ω) (z-(z-(0,1))) (z-a)+halfTurn z ω (z-a)-halfTurn z ω (z-(z-(0,1))) =
      passageTo ω a (z-(0,1)) := by
    rw [passageTo,dite_eq_left (sub_le_sub_left h z),passageTo,dite_eq_left h,←arrival_eq_passage]
    exact H2
  rw [e1] at HA
  rw [e2] at HB
  linarith only [HA,HB]

/-- The limiting reflected edge term has the correction from departure
versus arrival counting. -/
def terminalLead (B : BusemannField) (ω : Environment) : ℝ :=
    B ω 0 (0,1)+ω (0,1)-ω 0

/-- One term of the terminal increment approximation in L1, on the
original weights, with the actual moving half-turn. -/
theorem terminal_single_L1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (B : BusemannField) (hB : Measurable B) (a : Site) (z : ℕ→Site)
    (hreach : ∀ᶠ n in atTop,a≤z n-(0,1))
    (hL1 : Tendsto (fun n=>∫ ω,|passageError B 0 (0,1) (z n-a) ω| ∂iid μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ ω,|passageTo ω a (z n)-passageTo ω a (z n-(0,1))-terminalLead B (halfTurn (z n) ω)| ∂iid μ)
      atTop (𝓝 0) := by
  refine hL1.congr' ?_
  filter_upwards [hreach] with n hn
  have hw := iid_halfTurn μ (z n)
  have Hm : AEStronglyMeasurable (fun ω=>|passageError B 0 (0,1) (z n-a) ω|) (iid μ) :=
    (continuous_abs.measurable.comp (error_measurable B hB _ _ _)).aestronglyMeasurable
  have H := integral_map hw.measurable.aemeasurable (f:=fun ω=>|passageError B 0 (0,1) (z n-a) ω|)
    (by rw [hw.map_eq];exact Hm)
  rw [hw.map_eq] at H
  rw [H]
  apply integral_congr_ae
  filter_upwards with ω
  rw [terminal_difference_exact ω a (z n) hn]
  unfold terminalLead passageError
  congr 1
  ring

#print axioms terminal_difference_exact
#print axioms terminal_single_L1
end KpzJumpAudit
