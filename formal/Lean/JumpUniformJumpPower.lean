import JumpEventCover
import JumpUniformJumpMoment

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Uniform control of all changes in a deterministic mesh, localized
to any measurable event. Subdivision is applied before assigning ages. -/
theorem uniform_change_event (a b Bm : ℝ) (f : ∀ d : Icc a b, UniformTilt Bm d)
    (hab : a ≤ b) (hBm : 0 < Bm) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → ∀ (s : ℕ) (z : ℕ → Icc a b), Monotone z →
      ∀ H : Set Environment, MeasurableSet H →
      (∑ j ∈ Finset.range s, (LPP.iid LPP.uniformWeights).real
        (H ∩ originChange (f (z j)).B (f (z (j+1))).B)) ≤
        K * (u^(p+2)*(LPP.iid LPP.uniformWeights).real H + u/u^p) := by
  obtain ⟨c,D,B,hc,hD,hB,hb,hw⟩ := uniform_event_window_bound f hab hBm p
  obtain ⟨C,hC,hL⟩ := event_late_bound f hab hBm
  let D' := 2*D*((b+c/4)-(a-c/4))
  have hD' : 0 < D' := mul_pos (by positivity) (by linarith)
  obtain ⟨K,hK,h⟩ := event_time_budget p D' C hD' hC
  refine ⟨K,hK,?_⟩
  intro u hu s z hz H hH
  obtain ⟨N,hN⟩ := h u hu
  let δ := c / (B*↑(3*2^N+1:ℕ)) / 2
  obtain ⟨M,lo,hi,hord,hdis,hstep,href⟩ := event_change_refine f s z hz H δ (by unfold δ; positivity)
  let y := (LPP.iid LPP.uniformWeights).real H
  have hsum := age_dyadic_sum f lo hi H N (D' * (u^(p+1)*y + 1/u^p))
  refine href.trans ((hsum ?_).trans ((add_le_add (hL lo hi hord hdis _ (by positivity)) le_rfl).trans
    (hN y measureReal_nonneg)))
  intro m l n hm hm' hml
  apply event_window_cover f hab hc hD hb hw u hu H hH m l n hm hml lo hi hord hdis
  intro j
  apply (hstep j).trans
  unfold δ
  gcongr

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily) {a b : ℝ}

theorem J_grid_power_tail (hab : a ≤ b) :
    ∀ p : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 1 ≤ u →
      ∀ (x : LPP.Site) (s : ℕ) (z : ℕ → Icc a b), Monotone z →
        (LPP.iid LPP.uniformWeights).real {ω | 2*D*u^(p+2) ≤
          (((Finset.range s).filter fun j =>
            F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card : ℝ)} ≤ 1/u^(2*p+1) := by
  obtain ⟨Bm,hBm,H⟩ := uniform_stationary_profile_compact a b hab
  have h (j : Icc a b) : Nonempty (UniformTilt Bm j) := by
    obtain ⟨ν,B,hν,hlim,hrep,hb,hm,_,_⟩ := H j j.property
    exact ⟨⟨ν,B,hν,hlim,hrep,hb,hm⟩⟩
  let f : ∀ j : Icc a b, UniformTilt Bm j := fun j => Classical.choice (h j)
  intro p
  obtain ⟨D,hD,hE⟩ := uniform_change_event a b Bm f hab hBm p
  exact ⟨D,hD,M_event_grid F a b Bm f p D hD hE⟩

theorem JRight_jump_power_tail (hab : a ≤ b) (p : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 1 ≤ u → ∀ x : LPP.Site,
      (LPP.iid LPP.uniformWeights).real {ω | 2*D*u^(p+2) ≤
        (jumpCount (F.JRight x ω) a b : ℝ)} ≤ 1/u^(2*p+1) := by
  obtain ⟨D,hD,h⟩ := F.J_grid_power_tail hab p
  exact ⟨D,hD,fun u hu x => F.JRight_tail_of_grid hab _ _ (h u hu) x⟩

theorem JRight_jump_moment (hab : a ≤ b) (q : ℝ) (hq : 1 ≤ q) (hq₂ : q < 2) (x : LPP.Site) :
    Integrable (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)^q) (LPP.iid LPP.uniformWeights) :=
  F.JRight_moment_of_grid hab (F.J_grid_power_tail hab) q hq hq₂ x

#print axioms uniform_change_event
#print axioms J_grid_power_tail
#print axioms JRight_jump_power_tail
#print axioms JRight_jump_moment
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
