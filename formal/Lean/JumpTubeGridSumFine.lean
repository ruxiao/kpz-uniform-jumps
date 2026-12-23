import JumpTubeGridSumEarly
import JumpEventRefine

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

private theorem tubeGrid_age_index (p k : ℕ) (hk : k < 2^(p+2)) :
    k < 4 ∨ ∃ i ∈ Finset.range p, k ∈ Finset.Ico (2*2^(i+1)) (4*2^(i+1)) := by
  induction p with
  | zero => exact .inl hk
  | succ p ih =>
    by_cases hl : k < 2^(p+2)
    · rcases ih hl with h|⟨i, hi, h⟩
      · exact .inl h
      · exact .inr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), h⟩
    · refine .inr ⟨p, Finset.mem_range.mpr (Nat.lt_succ_self _), Finset.mem_Ico.mpr ?_⟩
      rw [show p.succ+2=p+2+1 by omega, pow_succ, pow_succ 2 (p+1)] at hk
      rw [pow_succ 2 (p+1)] at hl
      omega

private theorem tubeGrid_threshold (D : ℝ) (hD : 0 < D) (r p : ℕ) :
    10 + p*(D*((p:ℝ)+1)^r) < (11+D)*((p:ℝ)+1)^(r+1) := by
  have hR : (1:ℝ) ≤ ((p:ℝ)+1)^r := one_le_pow₀ (by simp)
  rw [pow_succ]
  linarith only [hR, show 0 ≤ D*((p:ℝ)+1)^r by positivity,
    show 0 ≤ (p:ℝ)*((p:ℝ)+1)^r by positivity]

private theorem tubeGrid_decay {A K c : ℝ} (hA : 0 < A) (hK : 0 < K) (hc : 0 < c)
    (p : ℕ) :
    A*((↑(2^(p+2):ℕ)):ℝ)^(-(1:ℝ)/4) + p*(K*Real.exp (-c*p)) ≤
      (A + 2*K/c) * Real.exp (-(min (Real.log 2/4) (c/2))*p) := by
  let ρ := min (Real.log 2/4) (c/2)
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hA.le) ?_
  · push_cast
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h := mul_le_mul_of_nonneg_right (show ρ ≤ Real.log 2/4 from min_le_left _ _) (Nat.cast_nonneg p)
    change _ ≤ -ρ * (p:ℝ)
    linarith only [h, Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  · have he : (c/2)*p ≤ Real.exp ((c/2)*p) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    calc
      _ = 2*K/c * ((c/2)*p * Real.exp (-c*p)) := by field_simp
      _ ≤ 2*K/c * (Real.exp ((c/2)*p) * Real.exp (-c*p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [←Real.exp_add, Real.exp_le_exp]
        have h := mul_le_mul_of_nonneg_right (show ρ ≤ c/2 from min_le_right _ _) (Nat.cast_nonneg p)
        change _ ≤ -ρ * (p:ℝ)
        linarith only [h]

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- A uniform bound on the count for a sufficiently fine disjoint family.
Here the earliest four layers have a deterministic bound, p dyadic windows
use the tube estimate, and the remaining ages use the power-law late bound. -/
theorem tubeGridFine_of_age (hab : a ≤ b) (hBm : 0 < Bm) (h : TubeAgeGridTail f) :
    ∃ (p₀ r : ℕ) (D K c : ℝ), 0 < r ∧ 0 < D ∧ 0 < K ∧ 0 < c ∧
    ∀ p : ℕ, p₀ ≤ p → ∃ ε : ℝ, 0 < ε ∧
    ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) → (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    (∀ j, (hi j:ℝ) - lo j ≤ ε) →
    (LPP.iid LPP.uniformWeights).real {ω | D*((p:ℝ)+1)^r ≤
      ((Finset.univ.filter fun j => ω ∈ originChange (f (lo j)).B (f (hi j)).B).card:ℝ)}
      ≤ K*Real.exp (-c*p) := by
  obtain ⟨p₀, r, D, K, c, hD, hK, hc, hage⟩ := h
  obtain ⟨A, hA, hlate⟩ := event_late_bound f hab hBm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨p₀, r+1, 11+D, A+2*K/c, min (Real.log 2/4) (c/2), by positivity,
    by positivity, by positivity, lt_min (by positivity) (by positivity), ?_⟩
  intro p hp
  refine ⟨1/((D+1)*2^p), by positivity, ?_⟩
  intro J _ lo hi hord hdis hmesh
  let B := fun j => (f (lo j)).B
  let C := fun j => (f (hi j)).B
  let late := fun j => lateChange (B j) (C j) (2^(p+2))
  let R := fun i : ℕ => fun ω : Environment => Finset.univ.filter fun j =>
    ω ∈ ageWindow (B j) (C j) (2*2^(i+1)) (4*2^(i+1))
  let bad := fun i : ℕ => {ω | D*((p:ℝ)+1)^r ≤ ((R i ω).card:ℝ)}
  let E := {ω | (11+D)*((p:ℝ)+1)^(r+1) ≤
    ((Finset.univ.filter fun j => ω ∈ originChange (B j) (C j)).card:ℝ)}
  let μ := LPP.iid LPP.uniformWeights
  have hsub : E ≤ᵐ[μ] (⋃ j, late j) ∪ (⋃ i ∈ Finset.range p, bad i) := by
    filter_upwards [tubeGrid_early_card f lo hi hord hdis] with ω he hw
    by_contra hnot
    have notLate : ∀ j, ω ∉ late j := fun j hj => hnot (Or.inl (mem_iUnion.mpr ⟨j,hj⟩))
    have hR (i : ℕ) (hi : i ∈ Finset.range p) : ((R i ω).card:ℝ) ≤ D*((p:ℝ)+1)^r := by
      have hx : ω ∉ bad i := fun hb => hnot (Or.inr (mem_iUnion₂.mpr ⟨i,hi,hb⟩))
      exact le_of_not_ge hx
    let early := Finset.univ.filter fun j => ω ∈ ageWindow (B j) (C j) 0 4
    let all := Finset.univ.filter fun j => ω ∈ originChange (B j) (C j)
    have cover : all ⊆ early ∪ (Finset.range p).biUnion (fun i => R i ω) := by
      intro j hj
      have hr : ω ∈ ⋃ k ∈ Finset.range (2^(p+2)), receivedBirth (B j) (C j) k := by
        by_contra h'
        exact notLate j ⟨(Finset.mem_filter.mp hj).2,h'⟩
      obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp hr
      rcases tubeGrid_age_index p k (Finset.mem_range.mp hk) with hearly|⟨i,hi,hwin⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_iUnion₂.mpr ⟨k, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hearly⟩, hk'⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mem_iUnion₂.mpr ⟨k,hwin,hk'⟩⟩⟩)
    have hcard : all.card ≤ 10 + ∑ i ∈ Finset.range p, (R i ω).card :=
      (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add he Finset.card_biUnion_le))
    have hb : (all.card:ℝ) ≤ 10 + ∑ i ∈ Finset.range p, ((R i ω).card:ℝ) := by
      exact_mod_cast hcard
    have hund := hb.trans (add_le_add (le_refl _) (Finset.sum_le_sum hR))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hund
    exact (not_le.mpr (tubeGrid_threshold D hD r p)) (le_trans hw hund)
  refine le_trans (b := μ.real ((⋃ j, late j) ∪ (⋃ i ∈ Finset.range p, bad i)))
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)) ?_
  refine (measureReal_union_le _ _).trans (le_trans ?_ (tubeGrid_decay hA hK hc p))
  refine add_le_add ((measureReal_iUnion_fintype_le late).trans
    (hlate lo hi hord hdis _ (by positivity))) ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hb (i : ℕ) (hi' : i ∈ Finset.range p) : μ.real (bad i) ≤ K*Real.exp (-c*p) := by
    have h₁ : 2 ≤ (2:ℕ)^(i+1) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ i+1))
    have h₂ : (2:ℕ)^(i+1) ≤ 2^p := Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi')
    exact hage p hp _ h₁ h₂ lo hi hord hdis hmesh
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.range p) hb)

#print axioms tubeGridFine_of_age
end KpzJumpAudit.FiniteLPP
