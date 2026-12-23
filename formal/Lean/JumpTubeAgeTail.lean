import JumpTubeAgeTailJoint
import JumpTubeScaleRaw

noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Profile LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- A sample with many received labels is translated once for the
whole family. The same middle restriction count then dominates all the
disjoint ordered cells together. -/
theorem tube_age_count_le_middle_tail {ι J : Type*} [Countable ι] [Fintype J] {Bm : ℝ}
    (slope : ι → ℝ) (g : ∀ i, UniformTilt Bm (slope i)) (lo hi : J → ι)
    (hord : ∀ j, slope (lo j) ≤ slope (hi j))
    (hdis : ∀ i j, i ≠ j → slope (hi i) ≤ slope (lo j) ∨ slope (hi j) ≤ slope (lo i))
    (l m Y : ℕ) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (hY : 0 < Y) (k : ℕ) :
    (LPP.iid LPP.uniformWeights).real {ω | k ≤ ageCount slope g lo hi l (2*m) ω} ≤
    (LPP.iid LPP.uniformWeights).real
      {ω | k ≤ visitorMiddle slope g (3*m) m (2*m) v 0 Y ω} := by
  let μ := LPP.iid LPP.uniformWeights
  let x := ⌈v * (↑(3*m:ℕ):ℝ)⌉
  let z := -(LPP.site x (3*m:ℕ))
  have hA : MeasurableSet {ω | k ≤ ageCount slope g lo hi l (2*m) ω} :=
    measurableSet_le measurable_const (ageCount_measurable slope g lo hi l (2*m))
  rw [← (LPP.iid_translate LPP.uniformWeights z).measureReal_preimage hA.nullMeasurableSet]
  refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
  filter_upwards [ageCount_le_middle slope g lo hi hord hdis l m Y v hv hY] with ω hω h
  exact h.trans hω

private theorem tube_birth_scale_three (d : ℝ) (m : ℕ) :
    birthScale m d ≤ 3 * tubeA d m := by
  let μ := LPP.uniformWeights
  let hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hu (k j : ℕ) : tubeA d (k+j) ≤ tubeA d k + tubeA d j :=
    (@timeScale_subadditive μ hd uniform_unit_ae (intercept (simplex μ) d) d k j).trans
      (sub_le_self _ zero_le_one)
  change tubeA d (3*m) ≤ _
  rw [show 3*m = m+m+m by omega]
  linarith only [hu (m+m) m, hu m m]

/-- A stretched exponential bound for the actual number of disjoint
slope cells receiving births of ages in [2m,4m). All sites and all
slope cells use the same iid Uniform environment. -/
theorem uniform_tube_age_tail {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)
    (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ C γ δ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < δ ∧ ∀ m : ℕ, 2 ≤ m → ∀ d : Icc a b,
    ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) → (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    (∀ j, |(lo j:ℝ) - d| ≤ δ / tubeA d m ∧ |(hi j:ℝ) - d| ≤ δ / tubeA d m) →
    ∀ l : ℕ, 0 < l →
    (LPP.iid LPP.uniformWeights).real {ω | l^20 ≤
      (Finset.univ.filter fun j => ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)).card} ≤
      C * exp (-γ * √(l:ℝ)) := by
  obtain ⟨r, ε, C₁, C₂, C₃, _, hε, _, _, h₃, hs, C, γ, hC, hγ, htail⟩ :=
    uniform_joint_visitor_stretched_tail a b Bm hab hBm f
  refine ⟨C, γ, ε/(6*C₃), hC, hγ, by positivity, ?_⟩
  intro m hm d J _ lo hi hord hdis hclose l hl
  cases isEmpty_or_nonempty J with
  | inl h =>
    have hz : ¬ l^20 ≤ 0 := not_le.mpr (by positivity)
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, hz,
      Set.ofPred_false, measureReal_empty]
    positivity
  | inr h =>
    let g : J ⊕ J → Icc a b := Sum.elim lo hi
    let slope := fun j => (g j : ℝ)
    let F := fun j => f (g j)
    have hn : 0 < 2*m := by omega
    have hr : ε/(6*C₃)/tubeA d m ≤ ε * birthScale (2*m) d / birthWidth r (2*m) d := by
      refine le_trans ?_ (hs.radius h₃ ε hε m (2*m) (by omega) (Or.inr rfl) d)
      unfold eventRadius
      rw [div_div, div_div]
      have hA := zero_lt_one.trans_le (birthScale_ge_one m d)
      apply div_le_div_of_nonneg_left hε.le (by positivity)
      calc
        _ ≤ 2*C₃*(3*tubeA d m) :=
          mul_le_mul_of_nonneg_left (tube_birth_scale_three d m) (by positivity)
        _ = _ := by ring
    have hd (i : J ⊕ J) :
        |slope i - d| ≤ ε * birthScale (2*m) d / birthWidth r (2*m) d := by
      cases i with
      | inl j => exact (hclose j).1.trans hr
      | inr j => exact (hclose j).2.trans hr
    have hv := uniform_contact_interior d
    have hY := tube_age_count_le_middle_tail slope F Sum.inl Sum.inr
      (fun j => hord j) (fun i j hne => hdis i j hne)
      (2*m) (2*m) (birthWidth r (2*m) d) (uniformContact d)
      ⟨hv.1.le, hv.2.le⟩ (hs.width_pos _ hn d) (l^20)
    rw [show 4*m = 2*(2*m) by omega]
    exact hY.trans (htail (2*m) hn d slope F hd l)

#print axioms tube_age_count_le_middle_tail
#print axioms uniform_tube_age_tail
end KpzJumpAudit.FiniteLPP
