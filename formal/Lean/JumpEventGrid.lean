import JumpEventTimeBudget
import JumpUniformJumpGrid

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Identify changes jointly after translating one and the same field.
This identity is needed at the event level, before taking probabilities. -/
theorem J_originChange (F : UniformBusemannFamily) {Bm d e : ℝ}
    (f : UniformTilt Bm d) (g : UniformTilt Bm e) (hde : d ≤ e) (x : LPP.Site) :
    ∀ᵐ ω ∂iid uniformWeights, F.J x d ω ≠ F.J x e ω ↔
      translate x ω ∈ originChange f.B g.B := by
  have ho : ∀ᵐ ω ∂iid uniformWeights,
      f.B ω (-(site 0 0)) (-(site (-1) 0)) ≠ g.B ω (-(site 0 0)) (-(site (-1) 0)) ↔
      ω ∈ originChange f.B g.B := by
    filter_upwards [actual_uniform_tilt_pair f g hde,
      actualTiltState_J_eq (uniform_contact_interior d) f.buse,
      actualTiltState_J_eq (uniform_contact_interior e) g.buse] with ω hord hf hg
    have h₁ := hf 0 (-1)
    have h₂ := hg 0 (-1)
    have h₃ := hord 0 (-1)
    rw [show (-1:ℤ)+1=0 by omega] at h₁ h₂ h₃
    rw [←h₁,←h₂]
    change (f.profile 0 ω 0-f.profile 0 ω (-1) ≠ g.profile 0 ω 0-g.profile 0 ω (-1)) ↔
      g.profile 0 ω (-1)-f.profile 0 ω (-1) < g.profile 0 ω 0-f.profile 0 ω 0
    constructor
    · intro hn
      linarith only [lt_of_le_of_ne h₃ hn]
    · intro hl hn
      linarith only [hl,hn]
  filter_upwards [F.J_compare f.buse x,F.J_compare g.buse x,
    (iid_translate uniformWeights x).quasiMeasurePreserving.ae ho] with ω hf hg h
  rw [hf,hg]
  exact h

/-- Integrate only over the upper level set. The event estimate
therefore contains its own probability on both sides. -/
theorem M_event_grid (F : UniformBusemannFamily) (a b Bm : ℝ)
    (f : ∀ d : Icc a b, UniformTilt Bm d) (p : ℕ) (K : ℝ) (hK : 0<K)
    (h : ∀ u : ℝ, 1≤u → ∀ (s : ℕ) (z : ℕ → Icc a b), Monotone z →
      ∀ (H : Set Environment), MeasurableSet H →
      (∑ j ∈ Finset.range s, (LPP.iid LPP.uniformWeights).real
        (H ∩ originChange (f (z j)).B (f (z (j+1))).B)) ≤
        K * (u^(p+2)*(LPP.iid LPP.uniformWeights).real H + u/u^p)) :
    ∀ u : ℝ, 1≤u → ∀ (x : LPP.Site) (s : ℕ) (z : ℕ → Icc a b), Monotone z →
      (LPP.iid LPP.uniformWeights).real {ω | 2*K*u^(p+2) ≤
        (((Finset.range s).filter fun j => F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card:ℝ)} ≤
        1/u^(2*p+1) := by
  intro u hu x s z hz
  let M := iid uniformWeights
  let E := fun j => originChange (f (z j)).B (f (z (j+1))).B
  let X := fun j => (E j).indicator (fun _ => (1:ℝ))
  let T := 2*K*u^(p+2)
  let H := {ω | T ≤ ∑ j ∈ Finset.range s, X j ω}
  have hE (j : ℕ) : MeasurableSet (E j) :=
    originChange_measurable _ _ (f (z j)).rep.1 (f (z (j+1))).rep.1
  have hH : MeasurableSet H := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun j _ => measurable_const.indicator (hE j))
  have htr : ∀ᵐ ω ∂M, ∀ j, F.J x (z j) ω ≠ F.J x (z (j+1)) ω ↔ translate x ω ∈ E j :=
    ae_all_iff.mpr fun j => J_originChange F (f (z j)) (f (z (j+1))) (hz (Nat.le_succ j)) x
  have he : {ω | T ≤ (((Finset.range s).filter fun j =>
      F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card:ℝ)} =ᵐ[M] translate x ⁻¹' H := by
    filter_upwards [htr] with ω hw
    change (T ≤ (((Finset.range s).filter fun j => F.J x (z j) ω ≠
      F.J x (z (j+1)) ω).card:ℝ)) ↔ T ≤ ∑ j ∈ Finset.range s, X j (translate x ω)
    have heq := Finset.filter_congr (s:=Finset.range s) (fun j _ => hw j)
    rw [heq, Finset.card_filter]
    simp [X,Set.indicator]
  rw [measureReal_congr he,(iid_translate uniformWeights x).measureReal_preimage hH.nullMeasurableSet]
  apply event_tail_from_budget K u _ p hK hu
  let Y := fun j => (H ∩ E j).indicator (fun _ => (1:ℝ))
  have hY (j : ℕ) : Integrable (Y j) M :=
    (integrable_const _).indicator (hH.inter (hE j))
  have hle : H.indicator (fun _ => T) ≤ᵐ[M] fun ω => ∑ j ∈ Finset.range s, Y j ω := by
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hh : ω ∈ H
    · rw [Set.indicator_of_mem hh]
      change T ≤ ∑ j ∈ Finset.range s, X j ω at hh
      have hz' : ω ∈ H := hh
      simpa only [X,Y,Set.indicator,mem_inter_iff,hz',true_and] using hh
    · rw [Set.indicator_of_notMem hh]
      exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  calc
    _ = ∫ ω, H.indicator (fun _ => T) ω ∂M := by
      rw [integral_indicator_const _ hH,smul_eq_mul,mul_comm]
    _ ≤ ∫ ω, ∑ j ∈ Finset.range s, Y j ω ∂M :=
      integral_mono_ae ((integrable_const T).indicator hH)
        (integrable_finsetSum _ fun j _ => hY j) hle
    _ = ∑ j ∈ Finset.range s, M.real (H ∩ E j) := by
      rw [integral_finsetSum _ (fun j _ => hY j)]
      apply Finset.sum_congr rfl
      intro j _
      unfold Y
      rw [integral_indicator_const _ (hH.inter (hE j)),smul_eq_mul,mul_one]
    _ ≤ _ := h u hu s z hz H hH

#print axioms J_originChange
#print axioms M_event_grid
end KpzJumpAudit.FiniteLPP
