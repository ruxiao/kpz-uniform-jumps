import JumpUniformBirthBound

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def originChange (B C : BusemannField) : Set Environment :=
  {ω | actualPairDifference B C ω 0 (-1) < actualPairDifference B C ω 0 0}

/-- Change at the origin edge carried by a positive label born exactly
k steps before the terminal. The index 1 uses the base layer -k-1. -/
def receivedBirth (B C : BusemannField) (k : ℕ) : Set Environment :=
  originChange B C ∩ {ω | (actualPairLabel B C (-(↑(k+1:ℕ))) (k+1) ω 0).1 = 1}

def lateChange (B C : BusemannField) (n : ℕ) : Set Environment :=
  originChange B C \ ⋃ k ∈ Finset.range n, receivedBirth B C k

theorem originChange_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C) :
    MeasurableSet (originChange B C) := by
  have hZ (x : ℤ) : Measurable fun s => actualPairDifference B C s 0 x :=
    (((measurable_pi_apply x).comp ((measurable_H _).comp (actualTiltState_measurable C hC))).sub
     ((measurable_pi_apply x).comp ((measurable_H _).comp (actualTiltState_measurable B hB))))
  exact measurableSet_lt (hZ _) (hZ _)

theorem receivedBirth_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C)
    (k : ℕ) : MeasurableSet (receivedBirth B C k) :=
  (originChange_measurable B C hB hC).inter (measurableSet_eq_fun
    (measurable_fst.comp (actualPairLabel_measurable B C hB hC _ _ _)) measurable_const)

theorem lateChange_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C)
    (n : ℕ) : MeasurableSet (lateChange B C n) :=
  (originChange_measurable B C hB hC).diff (Finset.measurableSet_biUnion _
    fun k _ => receivedBirth_measurable B C hB hC k)

theorem receivedBirth_trace {B C : BusemannField} {k : ℕ} {ω : Environment}
    (h : ω ∈ receivedBirth B C k) :
    let F := fun t => H t (actualTiltState B ω)
    let G := fun t => H t (actualTiltState C ω)
    (∀ c ≤ k, backTrace F c 0 0 = backTrace G c 0 0) ∧
      backTrace F (k+1) 0 0 ≠ backTrace G (k+1) 0 0 := by
  intro F G
  let base := -(↑(k+1:ℕ):ℤ)
  let y := (pairLabel F G base (k+1) 0).2
  have hL : pairLabel F G base (k+1) 0 = (1,y) := Prod.ext h.2 rfl
  rw [pairLabel_trace _ _ _ _ _ (by omega) (by omega)] at hL
  rw [show k+1-1 = k by omega, show base + ↑(k+1:ℕ) = 0 by unfold base; omega,
    show base + ↑(1:ℕ) = -(k:ℤ) by unfold base; omega] at hL
  obtain ⟨hc,hy,hb⟩ := hL
  refine ⟨hc,?_⟩
  rw [backTrace_succ_last,backTrace_succ_last,← hc k le_rfl,hy,zero_sub]
  exact hb

theorem receivedBirth_disjoint (B C : BusemannField) :
    Pairwise (fun i j => Disjoint (receivedBirth B C i) (receivedBirth B C j)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro ω hi hj
  obtain ⟨hi₁,hi₂⟩ := receivedBirth_trace hi
  obtain ⟨hj₁,hj₂⟩ := receivedBirth_trace hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact hi₂ (hj₁ _ h)
  · exact hj₂ (hi₁ _ h)

variable {Bm d e : ℝ} (f : UniformTilt Bm d) (g : UniformTilt Bm e)

theorem receivedBirth_rate (hde : d ≤ e) (k : ℕ) :
    (LPP.iid LPP.uniformWeights).real (receivedBirth f.B g.B k) =
    (LPP.iid LPP.uniformWeights).real (actualBirthSurvival f.B g.B k) := by
  let M := LPP.iid LPP.uniformWeights
  let base := -(↑(k+1:ℕ):ℤ)
  let L := actualPairLabel f.B g.B base (k+1)
  have hv := uniform_contact_interior d
  have hw := uniform_contact_interior e
  have hg := actual_pairLabel_geometry LPP.uniform_conditionB hv hw (uniform_contact_antitone hde)
    f.buse g.buse f.law g.law f.rep g.rep f.limit g.limit
  have he : receivedBirth f.B g.B k =ᵐ[M]
      {ω | (L ω 0).1 = 1 ∧ labelStart (L ω) 0} := by
    filter_upwards [hg] with ω Hω
    have h := (Hω base (k+1)).2 0
    rw [show base + ↑(k+1:ℕ) = 0 by unfold base; omega, show (0:ℤ)-1 = -1 by omega] at h
    change (ω ∈ originChange f.B g.B ∧ (L ω 0).1 = 1) ↔ _
    exact ⟨fun h' => ⟨h'.2,h.2 h'.1⟩,fun h' => ⟨h.1 ⟨h'.2,by rw [h'.1]; decide⟩,h'.1⟩⟩
  have hs := label_survival_intensity M L (k+1) 1
    (actualPairLabel_measurable f.B g.B f.rep.1 g.rep.1 _ _)
    (Filter.Eventually.of_forall fun ω x => (pairLabel_bounds _ _ base (k+1) x).2)
    (hg.mono fun ω H => (H base (k+1)).1)
    (fun j _ => actual_label_transport_shift hv hw f.buse g.buse f.rep.1 g.rep.1 base (k+1) 1 j)
  have ht := actual_birth_label_intensity hv hw f.buse g.buse f.rep.1 g.rep.1 base (k+1) 1
    (by omega) (by omega)
  rw [show k+1-1 = k by omega] at ht
  exact (measureReal_congr he).trans (hs.symm.trans ht)

/-- Exact remainder, with no unmarked label of artificial positive mass. -/
theorem lateChange_rate (hde : d ≤ e) (n : ℕ) :
    (LPP.iid LPP.uniformWeights).real (lateChange f.B g.B n) =
    ∑' k, (LPP.iid LPP.uniformWeights).real (actualBirthSurvival f.B g.B (k+n)) := by
  let M := LPP.iid LPP.uniformWeights
  let R := receivedBirth f.B g.B
  have hR := receivedBirth_measurable f.B g.B f.rep.1 g.rep.1
  have hsub : (⋃ k ∈ Finset.range n, R k) ⊆ originChange f.B g.B :=
    iUnion₂_subset fun _ _ => inter_subset_left
  have hd : Set.PairwiseDisjoint (↑(Finset.range n)) R :=
    fun _ _ _ _ h => receivedBirth_disjoint f.B g.B h
  have H := uniform_separation_identity d e hde f.B g.B f.buse g.buse
  unfold lateChange
  rw [measureReal_sdiff hsub (Finset.measurableSet_biUnion _ fun i _ => hR i),
    measureReal_biUnion_finset hd (fun i _ => hR i)]
  unfold originChange R
  simp_rw [receivedBirth_rate f g hde]
  rw [H.2,← H.1.sum_add_tsum_nat_add n]
  ring

#print axioms receivedBirth_rate
#print axioms lateChange_rate
end KpzJumpAudit.FiniteLPP
