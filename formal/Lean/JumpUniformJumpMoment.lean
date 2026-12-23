import JumpUniformJumpCount

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- Dyadic summation of a probability estimate. This lemma does not
assume beforehand that the requested moment exists. -/
theorem integrable_count_rpow_of_geometric_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) (hX : Measurable X)
    (q D A B : ℝ) (hq : 0 ≤ q) (hD : 0 < D) (hA : 1 < A) (hAB : A^q < B)
    (ht : ∀ n : ℕ, μ.real {ω | D*A^n ≤ (X ω : ℝ)} ≤ 1/B^n) :
    Integrable (fun ω => (X ω : ℝ)^q) μ := by
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hB : 0 < B := (Real.rpow_pos_of_pos hA₀ _).trans hAB
  let Y := fun ω => (X ω : ℝ)^q
  let L := fun n : ℕ => D*A^n
  let S := fun n : ℕ => {ω | L n ≤ (X ω : ℝ) ∧ (X ω : ℝ) < L (n+1)}
  let T := {ω | (X ω : ℝ) < D}
  have hm : Measurable Y := (measurable_of_countable (fun k : ℕ => (k:ℝ)^q)).comp hX
  have hm' : Measurable fun ω => (X ω : ℝ) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hX
  have hS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le measurable_const hm').inter (measurableSet_lt hm' measurable_const)
  have hY (u : ℝ) (ω : Ω) (hu : (X ω : ℝ) < u) : ‖Y ω‖ ≤ u^q := by
    unfold Y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hu.le hq
  have hi (n : ℕ) : IntegrableOn Y (S n) μ :=
    (integrable_const ((L (n+1))^q)).mono' hm.aestronglyMeasurable
      ((ae_restrict_mem (hS n)).mono fun ω hω => hY _ _ hω.2)
  have ht' : IntegrableOn Y T μ :=
    (integrable_const (D^q)).mono' hm.aestronglyMeasurable
      ((ae_restrict_mem (show MeasurableSet T from measurableSet_lt hm' measurable_const)).mono
        fun ω hω => hY _ _ hω)

  have hsum : Summable fun n => ∫ ω in S n, ‖Y ω‖ ∂μ := by
    have hr : A^q / B < 1 := (div_lt_one hB).mpr hAB
    refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left ((D*A)^q)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro n
    have hμn : μ.real (S n) ≤ 1/B^n :=
      (measureReal_mono (fun ω (h : ω ∈ S n) => h.1)).trans (ht n)
    calc
      _ ≤ ∫ _ in S n, (L (n+1))^q ∂μ :=
        setIntegral_mono_on (hi n).norm (integrable_const _) (hS n)
          (fun ω hω => hY _ _ hω.2)
      _ = μ.real (S n) * (L (n+1))^q := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1/B^n * (L (n+1))^q := mul_le_mul_of_nonneg_right hμn (by unfold L; positivity)
      _ = _ := by
        have he : L (n+1) = D*A*A^n := by unfold L; rw [pow_succ]; ring
        rw [he, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul hA₀.le, mul_comm (n:ℝ) q, Real.rpow_mul_natCast hA₀.le,
          div_pow]
        ring
  refine integrableOn_univ.mp ((integrableOn_union.mpr
    ⟨ht', integrableOn_iUnion_of_summable_integral_norm hi hsum⟩).mono_set ?_)
  intro ω _
  by_cases h : (X ω : ℝ) < D
  · exact Or.inl h
  right
  have hex : ∃ n : ℕ, (X ω : ℝ) < L n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((X ω : ℝ)/D) hA
    exact ⟨n, (div_lt_iff₀' hD).mp hn⟩
  have hk := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero => rw [he] at hk; exact (h (by simpa [L] using hk)).elim
  | succ k =>
    rw [he] at hk
    exact Set.mem_iUnion.mpr ⟨k, le_of_not_gt (Nat.find_min hex (by omega)), hk⟩

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily) {a b : ℝ}

/-- The family of finite-grid tail estimates implies every real moment
strictly below two for the actual closed-interval jump count. -/
theorem JRight_moment_of_grid (hab : a ≤ b)
    (h : ∀ p : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 1 ≤ u →
      ∀ (x : LPP.Site) (s : ℕ) (z : ℕ → Icc a b), Monotone z →
        (iid uniformWeights).real {ω | 2*D*u^(p+2) ≤
          (((Finset.range s).filter fun j =>
            F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card : ℝ)} ≤ 1/u^(2*p+1))
    (q : ℝ) (hq : 1 ≤ q) (hq₂ : q < 2) (x : LPP.Site) :
    Integrable (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)^q) (iid uniformWeights) := by
  obtain ⟨p, hp⟩ := exists_nat_gt ((2*q-1)/(2-q))
  have hp' := (div_lt_iff₀ (by linarith : 0 < 2-q)).mp hp
  obtain ⟨D, hD, ht⟩ := h p
  refine integrable_count_rpow_of_geometric_tail _ _ (F.JRight_count_measurable x a b)
    q (2*D) (2^(p+2)) (2^(2*p+1)) (by linarith) (by positivity)
    (one_lt_pow₀ (by norm_num) (by omega)) ?_ ?_
  · rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast (2:ℝ) (2*p+1)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    linarith
  · intro n
    rw [← pow_mul, mul_comm (p+2) n, pow_mul, ← pow_mul (2:ℝ) (2*p+1),
      mul_comm (2*p+1) n, pow_mul]
    exact F.JRight_tail_of_grid hab _ _ (ht _ (one_le_pow₀ (by norm_num))) x

#print axioms integrable_count_rpow_of_geometric_tail
#print axioms JRight_moment_of_grid
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
