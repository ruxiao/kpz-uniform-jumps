import JumpUniformBirthBound
import JumpRightLimitStep

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

private theorem ae_integrable_eq_of_order {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : g ≤ᵐ[μ] f) (hi : (∫ w, f w ∂μ) ≤ ∫ w, g w ∂μ) : f =ᵐ[μ] g := by
  have hz : 0 ≤ᵐ[μ] fun w => f w - g w :=
    h.mono fun _ ha => sub_nonneg.mpr ha
  have he := (integral_eq_zero_iff_of_nonneg_ae hz (hf.sub hg)).mp
    (by rw [integral_sub hf hg, le_antisymm hi (integral_mono_ae hg hf h), sub_self])
  exact he.mono fun _ he' => sub_eq_zero.mp he'

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

/-- Right-continuous modification on the original iid probability space.
Only rational directions are sampled for this definition. -/
def JRight (x : LPP.Site) (ω : Environment) (d : ℝ) : ℝ :=
  ratRight (fun q : ℚ => F.J x q ω) d

theorem JRight_measurable (x : LPP.Site) :
    Measurable fun p : Environment × ℝ => F.JRight x p.1 p.2 :=
  measurable_ratRight (fun ω q => F.J x q ω) (fun q => F.J_measurable x q)

theorem JRight_measurable_at (x : LPP.Site) (d : ℝ) :
    Measurable fun ω => F.JRight x ω d :=
  (F.JRight_measurable x).comp (measurable_id.prodMk measurable_const)

theorem JRight_mono (x : LPP.Site) (ω : Environment) : Monotone (F.JRight x ω) :=
  ratRight_mono _

theorem JRight_rightLim (x : LPP.Site) (ω : Environment) (d : ℝ) :
    Function.rightLim (F.JRight x ω) d = F.JRight x ω d := ratRight_rightLim _ d

theorem JRight_continuousWithinAt (x : LPP.Site) (ω : Environment) (d : ℝ) :
    ContinuousWithinAt (F.JRight x ω) (Ici d) d := ratRight_continuousWithinAt _ d

theorem JRight_leftLim_measurable (x : LPP.Site) :
    Measurable fun p : Environment × ℝ => Function.leftLim (F.JRight x p.1) p.2 :=
  measurable_mono_leftLim _ (F.JRight_measurable_at x) (F.JRight_mono x)

theorem JRight_jump_measurable (x : LPP.Site) :
    MeasurableSet {p : Environment × ℝ | ¬ContinuousAt (F.JRight x p.1) p.2} := by
  simp only [mono_jump_iff (F.JRight_mono _ _) (F.JRight_rightLim _ _)]
  exact measurableSet_lt (F.JRight_leftLim_measurable x) (F.JRight_measurable x)

theorem J_rat_mono (x : LPP.Site) :
    ∀ᵐ ω ∂iid uniformWeights, Monotone (fun q : ℚ => F.J x q ω) := by
  unfold Monotone
  exact ae_all_iff.mpr fun q => ae_all_iff.mpr fun r => ae_all_iff.mpr fun h =>
    F.J_order x _ _ (Rat.cast_le.mpr h)

/-- At each deterministic slope, the right limit agrees almost surely
with the genuine directional increment. Its exact mean closes the squeeze. -/
theorem JRight_eq (x : LPP.Site) (d : ℝ) :
    (fun ω => F.JRight x ω d) =ᵐ[iid uniformWeights] F.J x d := by
  have hlo : F.J x d ≤ᵐ[iid uniformWeights] fun ω => F.JRight x ω d := by
    have hq : ∀ᵐ ω ∂iid uniformWeights, ∀ q : ℚ, d < (q:ℝ) → F.J x d ω ≤ F.J x q ω :=
      ae_all_iff.mpr fun _ => ae_all_iff.mpr fun h => F.J_order x _ _ h.le
    filter_upwards [F.J_rat_mono x, hq] with ω ho hu
    exact le_ratRight _ (by rw [ratOrdered_eq ho]; exact hu)
  have hup (q : ℚ) (hq : d < (q:ℝ)) :
      (fun ω => F.JRight x ω d) ≤ᵐ[iid uniformWeights] F.J x q := by
    filter_upwards [F.J_rat_mono x] with ω ho
    simpa only [JRight, ratOrdered_eq ho] using ratRight_le (fun r => F.J x r ω) hq
  obtain ⟨r, hr⟩ := exists_rat_gt d
  have hint := integrable_of_le_of_le (F.JRight_measurable_at x d).aestronglyMeasurable
    hlo (hup r hr) (F.J_mean x d).1 (F.J_mean x r).1
  refine ae_integrable_eq_of_order hint (F.J_mean x d).1 hlo ?_
  rw [(F.J_mean x d).2]
  by_contra! h
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
  exact hq'.not_ge ((integral_mono_ae hint (F.J_mean x q).1 (hup q hq)).trans_eq
    (F.J_mean x q).2)

theorem JRight_mean (x : LPP.Site) (d : ℝ) :
    Integrable (fun ω => F.JRight x ω d) (iid uniformWeights) ∧
      (∫ ω, F.JRight x ω d ∂iid uniformWeights) = d :=
  ⟨(F.J_mean x d).1.congr (F.JRight_eq x d).symm,
    (integral_congr_ae (F.JRight_eq x d)).trans (F.J_mean x d).2⟩

/-- There are no deterministic jumps, even before using the birth bound. -/
theorem JRight_continuousAt (x : LPP.Site) (d : ℝ) :
    ∀ᵐ ω ∂iid uniformWeights, ContinuousAt (F.JRight x ω) d := by
  let L := fun ω => Function.leftLim (F.JRight x ω) d
  have hM : Measurable L :=
    (F.JRight_leftLim_measurable x).comp (measurable_id.prodMk measurable_const)
  have hup : L ≤ᵐ[iid uniformWeights] fun ω => F.JRight x ω d :=
    ae_of_all _ fun ω => (F.JRight_mono x ω).leftLim_le le_rfl
  have hlo (r : ℝ) (hr : r < d) : (fun ω => F.JRight x ω r) ≤ᵐ[iid uniformWeights] L :=
    ae_of_all _ fun ω => (F.JRight_mono x ω).le_leftLim hr
  have hint := integrable_of_le_of_le hM.aestronglyMeasurable (hlo (d-1) (by linarith))
    hup (F.JRight_mean x _).1 (F.JRight_mean x _).1
  have he : (fun ω => F.JRight x ω d) =ᵐ[iid uniformWeights] L := by
    refine ae_integrable_eq_of_order (F.JRight_mean x d).1 hint hup ?_
    rw [(F.JRight_mean x d).2]
    by_contra! h
    obtain ⟨r, hr, hr'⟩ := exists_between h
    exact hr.not_ge ((F.JRight_mean x r).2.symm.trans_le
      (integral_mono_ae (F.JRight_mean x r).1 hint (hlo r hr')))
  filter_upwards [he] with ω hω
  rw [(F.JRight_mono x ω).continuousAt_iff_leftLim_eq_rightLim, F.JRight_rightLim]
  exact hω.symm

/-- All rational slopes in a compact interval are covered by a single
countable grid, without any restriction on the endpoints. -/
theorem J_rat_finite (x : LPP.Site) (a b : ℝ) (hab : a ≤ b) :
    ∀ᵐ ω ∂iid uniformWeights,
      ((fun q : ℚ => F.J x q ω) '' {q : ℚ | (q:ℝ) ∈ Icc a b}).Finite := by
  let s := {q : ℚ | (q:ℝ) ∈ Icc a b}
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ae_of_all _ fun _ => (Set.finite_empty.subset hs.subset).image _
  obtain ⟨w, hw⟩ := (Set.to_countable s).exists_eq_range hs
  have hmem : ∀ n, (w n:ℝ) ∈ Icc a b := fun n =>
    show w n ∈ s from hw.symm ▸ (Set.mem_range_self n)
  let z : ℕ → Icc a b := fun n => ⟨w n, hmem n⟩
  filter_upwards [F.J_countable_grid (uniform_birth_grid_estimate a b hab) x z] with ω hfin
  apply hfin.subset
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨n, rfl⟩ := hw.subset hq
  exact ⟨n, rfl⟩

/-- The local jump theorem, on one common event for all lattice points
and all compact slope intervals. -/
theorem JRight_step :
    ∀ᵐ ω ∂iid uniformWeights, ∀ x : LPP.Site, LocalJumpStep (F.JRight x ω) := by
  refine ae_all_iff.mpr fun x => ?_
  have h : ∀ᵐ ω ∂iid uniformWeights, ∀ n : ℕ,
      ((fun q : ℚ => F.J x q ω) '' {q : ℚ | (q:ℝ) ∈ Icc (-(n:ℝ)) n}).Finite :=
    ae_all_iff.mpr fun n => F.J_rat_finite x _ _ (by simp)
  filter_upwards [F.J_rat_mono x, h] with ω ho hf
  apply mono_step_of_finite (F.JRight_mono x ω) (F.JRight_rightLim x ω)
  intro a b
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-a) b)
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hn
  have hfa : ((fun q : ℚ => F.J x q ω) '' {q : ℚ | (q:ℝ) ∈ Icc a n}).Finite :=
    (hf n).subset (Set.image_mono (fun _ hq => ⟨(by linarith : -(n:ℝ) ≤ a).trans hq.1, hq.2⟩))
  exact ratRight_image_finite ho hb hfa

theorem JRight_bounded_changes :
    ∀ᵐ ω ∂iid uniformWeights, ∀ (x : LPP.Site) (a b : ℝ), ∃ K : ℕ,
      ∀ (n : ℕ) (z : ℕ → Icc a b), Monotone z →
      ((Finset.range n).filter fun j =>
        F.JRight x ω (z j) ≠ F.JRight x ω (z (j+1))).card ≤ K := by
  filter_upwards [F.JRight_step] with ω h x a b
  exact (h x).bounded_changes (F.JRight_mono x ω) a b

#print axioms JRight_eq
#print axioms JRight_continuousAt
#print axioms JRight_jump_measurable
#print axioms JRight_step
#print axioms JRight_bounded_changes
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
