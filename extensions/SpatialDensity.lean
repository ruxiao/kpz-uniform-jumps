import SpatialAsymptotic

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Simultaneous agreement with the height-difference convention, including at random jumps. -/
theorem spaceInc_height (F : UniformBusemannFamily) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ (t i : ℤ) (L : ℕ) (d : ℝ),
      spaceInc F t i L ω d =
        F.slopeRight d ω (-(site (i+L) t)) 0 - F.slopeRight d ω (-(site i t)) 0 := by
  filter_upwards [F.slopeRight_all] with ω h t i L d
  exact eq_sub_of_add_eq ((h.2 d).cocycle _ _ _)

/-- The union is over the elementary spatial increments, without changing the sample. -/
def spatialSlopeSet (F : UniformBusemannFamily) (ω : Environment) : Set ℝ :=
  {d | ∃ x : LPP.Site, ¬ContinuousAt (F.JRight x ω) d}

theorem slope_mem_of_spaceInc_jump (F : UniformBusemannFamily) (ω : Environment)
    (t i : ℤ) (L : ℕ) (d : ℝ) (hj : ¬ContinuousAt (spaceInc F t i L ω) d) :
    d ∈ spatialSlopeSet F ω := by
  by_contra h
  have hs : ContinuousAt (fun r x => F.JRight x ω r) d := by
    apply continuousAt_pi.mpr
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  have hp : ContinuousAt (fun r => (ω,fun x => F.JRight x ω r)) d :=
    continuousAt_const.prodMk hs
  have hpair := (pairFromJ_continuous (-(site (i+L) t)) (-(site i t))).continuousAt.comp hp
  apply hj
  unfold spaceInc UniformBusemannFamily.slopeRight UniformBusemannFamily.pairVersion
  simp [UniformBusemannFamily.JSide]
  exact hpair

/-- Almost surely the elementary jump slopes form a countable dense set. -/
theorem uniform_spatial_dense (F : UniformBusemannFamily) :
    ∀ᵐ ω ∂iid uniformWeights,
      (spatialSlopeSet F ω).Countable ∧ Dense (spatialSlopeSet F ω) := by
  obtain ⟨c,hc,h⟩ := uniform_spatial_asymptotic_all
  filter_upwards [F.JRight_step,F.slopeRight_all,h F] with ω he hs hω
  constructor
  · have H : (⋃ x : LPP.Site, ⋃ n : ℕ,
        jumpPoints (F.JRight x ω) (-(n:ℝ)) n).Countable :=
      Set.countable_iUnion fun x => Set.countable_iUnion fun n =>
        ((he x).jumps _ _).countable
    apply H.mono
    rintro d ⟨x,hx⟩
    have hn : max (-d) d ≤ (⌈max (-d) d⌉₊:ℝ) := Nat.le_ceil _
    obtain ⟨hl,hr⟩ := max_le_iff.mp hn
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨⌈max (-d) d⌉₊,⟨by constructor <;> linarith,hx⟩⟩⟩
  · apply dense_of_exists_between
    intro a b hab
    obtain ⟨u,hau,hub⟩ := exists_between hab
    obtain ⟨v,huv,hvb⟩ := exists_between hub
    obtain ⟨L,hm,hL⟩ := ((hω 0 0 u v huv).and (eventually_gt_atTop 0)).exists
    have hl : 0 < (L:ℝ) := by exact_mod_cast hL
    have hp : 0 < spaceCount F 0 0 L u v ω := by
      have hc' := hc u v huv
      have ht := Real.log_pos (show 1 < (L:ℝ)+1 by linarith)
      exact lt_of_lt_of_le (by positivity) hm
    unfold spaceCount at hp
    have hn : 0 < (jumpPoints (spaceInc F 0 0 L ω) u v).ncard := by exact_mod_cast hp
    have hstep : LocalJumpStep (spaceInc F 0 0 L ω) := hs.1 _ _
    obtain ⟨d,⟨h1,h2⟩,hj⟩ := (Set.ncard_pos (hstep.jumps u v)).mp hn
    exact ⟨d,slope_mem_of_spaceInc_jump F ω 0 0 L d hj, hau.trans_le h1, h2.trans_lt hvb⟩

theorem uniform_spatial_dense_result :
    ∃ F : UniformBusemannFamily,
      (∀ d, BusemannLimit uniformWeights (uniformContact d) (F.slopeRight d)) ∧
      ∀ᵐ ω ∂iid uniformWeights, (∀ x, LocalJumpStep (F.JRight x ω)) ∧
        (spatialSlopeSet F ω).Countable ∧ Dense (spatialSlopeSet F ω) := by
  obtain ⟨F,_⟩ := uniform_jump_theorem
  exact ⟨F, fun d => F.pairVersion_limit false d, F.JRight_step.and (uniform_spatial_dense F)⟩

#print axioms spaceInc_height
#print axioms uniform_spatial_dense
#print axioms uniform_spatial_dense_result
end KpzJumpAudit.FiniteLPP
