import JumpPairStretchedPath

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP.UniformBusemannFamily

variable (F : UniformBusemannFamily)

/-- Finite-grid input, with the same ordering and constants as
tubeGridTail_of_age, for each compact slope interval separately. -/
def JGridStretched : Prop :=
  ∀ a b : ℝ, a ≤ b → ∃ (p₀ m : ℕ) (D K c : ℝ), 0 < m ∧ 0 < D ∧ 0 < K ∧ 0 < c ∧
    ∀ p : ℕ, p₀ ≤ p → ∀ (x : LPP.Site) (s : ℕ) (z : ℕ → Icc a b), Monotone z →
      (iid uniformWeights).real {ω | D*((p:ℝ)+1)^m ≤
        (((Finset.range s).filter fun j => F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card : ℝ)}
        ≤ K * Real.exp (-c*p)

/-- A single-site tail suffices. There is no moment hypothesis. -/
def JRightStretched : Prop :=
  ∀ a b : ℝ, a ≤ b → ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
    ∀ (x : LPP.Site) (t : ℝ), 0 ≤ t → (iid uniformWeights).real
      {ω | t ≤ (jumpCount (F.JRight x ω) a b : ℝ)} ≤ C * Real.exp (-γ*t^β)

theorem JRightStretched_of_grid (H : F.JGridStretched) : F.JRightStretched := by
  intro a b hab
  obtain ⟨p₀,m,D,K,c,hm,hD,hK,hc,h⟩ := H a b hab
  obtain ⟨C,γ,β,hC,hγ,hβ,hJ⟩ := F.JRight_stretched_of_grid hab p₀ m hm hD hK.le hc h
  exact ⟨C,γ,β,hC,hγ,hβ,fun x => (hJ x).1⟩

/-- For every fixed pair the tail and all moments concern the actual
set of discontinuities, including either endpoint if it is a jump. -/
theorem slopeRight_stretched_of_J (H : F.JRightStretched) {a b : ℝ} (hab : a ≤ b)
    (x y : LPP.Site) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
      (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
        {ω | t ≤ ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)}
        ≤ C * Real.exp (-γ*t^β)) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable
        (fun ω => ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)^q)
        (iid uniformWeights) := by
  obtain ⟨C,γ,β,hC,hγ,hβ,h⟩ := H a b hab
  obtain ⟨D,δ,hD,hδ,hpair⟩ := pair_jump_tail hC hγ F.JRight F.JRight_step h x y
  refine ⟨D,δ,β,hD,hδ,hβ,hpair,?_⟩
  intro q hq
  exact F.slopeRight_moment_of_J hq (fun z => integrable_count_rpow_of_stretched _ _
    (F.JRight_count_measurable z a b) hβ hγ hC.le (h z) q hq) x y

/-- Increasing direction reverses the order of slopes. We use the
left limit in slope before counting on the reflected interval. -/
theorem directionRight_stretched_of_J (H : F.JRightStretched)
    {a b : InteriorDirection} (hab : a ≤ b) (x y : LPP.Site) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
      (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
        {ω | t ≤ ({v ∈ Icc a b | ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)}
        ≤ C * Real.exp (-γ*t^β)) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable
        (fun ω => ({v ∈ Icc a b | ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)^q)
        (iid uniformWeights) := by
  let u := increasingSlope a
  let v := increasingSlope b
  obtain ⟨C,γ,β,hC,hγ,hβ,h⟩ := H (-v) (-u) (neg_le_neg (increasingSlope_strictMono.monotone hab))
  have hside (z : LPP.Site) (t : ℝ) (ht : 0 ≤ t) :
      (iid uniformWeights).real {ω | t ≤ (jumpCount (F.JSide true z ω) u v : ℝ)}
        ≤ C * Real.exp (-γ*t^β) := by
    refine le_trans ?_ (h z t ht)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [F.JRight_step] with ω hs hω
    exact le_trans hω (Nat.cast_le.mpr (count_reflected_le (F.JRight_mono z ω) (hs z) u v))
  obtain ⟨D,δ,hD,hδ,hpair⟩ := pair_jump_tail hC hγ (F.JSide true) (F.JSide_step true) hside x y
  refine ⟨D,δ,β,hD,hδ,hβ,?_,?_⟩
  · intro t ht
    refine le_trans ?_ (hpair t ht)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have he := direction_ncard (fun r => F.pairVersion true r ω x y) a b
    exact (congrArg (fun n : ℕ => t ≤ (n:ℝ)) he).mp hω
  · intro q hq
    exact F.directionRight_moment_of_J hq (fun z => integrable_count_rpow_of_stretched _ _
      (F.JRight_count_measurable z (-v) (-u)) hβ hγ hC.le (h z) q hq) x y

theorem slopeRight_stretched_of_grid (H : F.JGridStretched) {a b : ℝ}
    (hab : a ≤ b) (x y : LPP.Site) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
      (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
        {ω | t ≤ ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)}
        ≤ C * Real.exp (-γ*t^β)) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable
        (fun ω => ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)^q)
        (iid uniformWeights) :=
  F.slopeRight_stretched_of_J (F.JRightStretched_of_grid H) hab x y

theorem directionRight_stretched_of_grid (H : F.JGridStretched) {a b : InteriorDirection}
    (hab : a ≤ b) (x y : LPP.Site) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
      (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
        {ω | t ≤ ({v ∈ Icc a b | ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)}
        ≤ C * Real.exp (-γ*t^β)) ∧
      ∀ q : ℝ, 0 ≤ q → Integrable
        (fun ω => ({v ∈ Icc a b | ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)^q)
        (iid uniformWeights) :=
  F.directionRight_stretched_of_J (F.JRightStretched_of_grid H) hab x y

#print axioms JRightStretched_of_grid
#print axioms slopeRight_stretched_of_J
#print axioms directionRight_stretched_of_J
#print axioms slopeRight_stretched_of_grid
#print axioms directionRight_stretched_of_grid
end KpzJumpAudit.FiniteLPP.UniformBusemannFamily
