import JumpAgeWindow

noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Spend half of the geometric rate absorbing the polynomial number
of candidate blocks. The finite initial range is covered by one. -/
theorem tube_packing_tail_absorb (γ C δ : ℝ)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1)
    (Q L : ℕ) (hQ : 0 < Q) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ∀ (l : ℕ) (z : ℝ), z ≤ 1 →
      (L ≤ l → z ≤ C * exp (-γ * √(l:ℝ)) + (Q:ℝ)*(l:ℝ)^9*δ^(l/Q)) →
      z ≤ K * exp (-ρ * √(l:ℝ)) := by
  let N := max L (2*Q)
  let η := (-Real.log δ)/(2*(Q:ℝ))
  let ρ := min γ (η/2)
  let B := (Nat.factorial 18:ℝ)/(η/2)^18
  have hη : 0 < η := div_pos (neg_pos.mpr (Real.log_neg hδ hδ')) (by positivity)
  have hρ : 0 < ρ := lt_min hγ (by positivity)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨C + Q*B + exp (ρ*√(N:ℝ)), ρ, by positivity, hρ, ?_⟩
  intro l z hz ht
  by_cases hn : N ≤ l
  · have hl : 2*Q ≤ l := (le_max_right _ _).trans hn
    have hl' : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have he (x : ℝ) (hx : ρ ≤ x) : exp (-x*√(l:ℝ)) ≤ exp (-ρ*√(l:ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx) (sqrt_nonneg _))
    have hpoly : exp (-(η/2)*√(l:ℝ)) ≤ B/(l:ℝ)^9 :=
      exp_sqrt_polynomial (η/2) l (by positivity) hl' 9
    have hgeom : δ^(l/Q) ≤ B/(l:ℝ)^9 * exp (-ρ * √(l:ℝ)) := by
      refine (geometric_block_sqrt δ hδ hδ' Q l hQ hl).trans ?_
      change exp (-η*√(l:ℝ)) ≤ _
      rw [show -η*√(l:ℝ) = -(η/2)*√(l:ℝ) + -(η/2)*√(l:ℝ) by ring, Real.exp_add]
      exact mul_le_mul hpoly (he _ (min_le_right _ _)) (by positivity) (by positivity)
    refine (ht ((le_max_left _ _).trans hn)).trans ?_
    calc
      _ ≤ C * exp (-ρ*√(l:ℝ)) + (Q:ℝ)*(l:ℝ)^9*(B/(l:ℝ)^9 * exp (-ρ*√(l:ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left (he _ (min_le_left _ _)) hC)
          (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ = (C + Q*B)*exp (-ρ*√(l:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hln : (l:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hn)
    have he : exp (ρ*√(l:ℝ)) ≤ C + Q*B + exp (ρ*√(N:ℝ)) :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hln) hρ.le)).trans
        (le_add_of_nonneg_left (by positivity))
    refine hz.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (by positivity)))
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

/-- A large middle count forces a large packing on at least one outer
slab, on the same environment. -/
theorem tube_visitor_product_tail (γ C δ : ℝ)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ < 1)
    (Q L : ℕ) (hQ : 0 < Q) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧
    ∀ (m : ℕ) (v W : ℝ) {ι : Type*} [Countable ι] {Bm : ℝ}
      (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j)),
      (∀ u : ℕ, u=0 ∨ u=2*m → ∀ l≥L,
        (LPP.iid LPP.uniformWeights).real
          {ω | l^10 ≤ visitorOuter slope f (3*m) u (u+m) v 0 W ω} ≤
          C*exp (-γ*√(l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q)) →
      ∀ l : ℕ, (LPP.iid LPP.uniformWeights).real
        {ω | l^20 ≤ visitorMiddle slope f (3*m) m (2*m) v 0 W ω} ≤ K * exp (-ρ * √(l:ℝ)) := by
  obtain ⟨K, ρ, hK, hρ, htail⟩ := tube_packing_tail_absorb γ C δ hγ hC hδ hδ' Q L hQ
  refine ⟨2*K, ρ, by positivity, hρ, ?_⟩
  intro m v W ι _ Bm slope f ht l
  let μ := LPP.iid LPP.uniformWeights
  let X := visitorOuter slope f (3*m) 0 m v 0 W
  let Y := visitorOuter slope f (3*m) (2*m) (3*m) v 0 W
  let D := visitorMiddle slope f (3*m) m (2*m) v 0 W
  have hx : μ.real {ω | l^10 ≤ X ω} ≤ K * exp (-ρ * √(l:ℝ)) :=
    htail l _ measureReal_le_one (by simpa only [X, Nat.zero_add] using
      (fun hl => ht 0 (Or.inl rfl) l hl))
  have hy : μ.real {ω | l^10 ≤ Y ω} ≤ K * exp (-ρ * √(l:ℝ)) :=
    htail l _ measureReal_le_one (by simpa only [Y, show 2*m+m = 3*m by omega] using
      (fun hl => ht (2*m) (Or.inr rfl) l hl))
  have hsub : {ω | l^20 ≤ D ω} ≤ᵐ[μ] {ω | l^10 ≤ X ω} ∪ {ω | l^10 ≤ Y ω} := by
    filter_upwards [visitorMiddle_le_product slope f (3*m) m (2*m) (by omega)
      (by omega) v 0 W] with ω hp hω
    change l^10 ≤ X ω ∨ l^10 ≤ Y ω
    by_contra! hh
    have hlt := Nat.mul_lt_mul_of_lt_of_lt hh.1 hh.2
    rw [← pow_add] at hlt
    exact (lt_irrefl _) (lt_of_le_of_lt (le_trans hω hp) hlt)
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans ?_
  refine (measureReal_union_le _ _).trans ((add_le_add hx hy).trans_eq ?_)
  ring

#print axioms tube_packing_tail_absorb
#print axioms tube_visitor_product_tail
end KpzJumpAudit.FiniteLPP
