import JumpBirthCover
import JumpBirthRefine
import JumpBirthScale

noncomputable section
open Classical MeasureTheory Set LPP
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)
    (hab : a ≤ b) (r : ℕ) (ε K C₁ C₂ C₃ : ℝ)
    (hε : 0 < ε) (hK : 0 ≤ K) (h₁ : 0 < C₁) (h₂ : 0 < C₂) (h₃ : 0 < C₃)
    (hs : ∀ m : ℕ, 0 < m → ∀ d : Icc a b,
      let A := birthScale m d
      let W := (birthWidth r m d : ℝ)
      ((3*m:ℕ):ℝ) ≤ C₁*W*A^2 ∧ A^2 ≤ C₂*W ∧ W ≤ C₃*A^2)
    (hloc : LocalBirthBound f r ε K)

include hab hε hK h₁ h₂ h₃ hs hloc

private theorem birthGrid_rescaled (n : ℕ) (z : ℕ → Icc a b) (hz : Monotone z)
    (k : ℕ) (hk : 2 ≤ k) :
    ((k:ℝ)+1)^((5:ℝ)/4) *
      (∑ j ∈ Finset.range n, (iid uniformWeights).real
        (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)) ≤
    2 * (4*(4*C₁*C₃)^((1:ℝ)/4)*K/ε) * ((b + ε*C₂/4) - (a - ε*C₂/4)) := by
  let m := k/2
  have hm : 0 < m := by unfold m; omega
  have hmk : 2*m ≤ k := by unfold m; omega
  have hkm : k+1 ≤ 4*m := by unfold m; omega
  let δ := ε / ((3*m+1:ℕ):ℝ)
  let D := 4*(4*C₁*C₃)^((1:ℝ)/4)*K/ε
  let q := ((k:ℝ)+1)^((5:ℝ)/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨M, lo, hi, hord, hdis, hstep, hgrid⟩ := birth_grid_refine f n z hz k (δ/2) (by positivity)
  let P := Fin n × Fin M
  let rate := fun p : P => (iid uniformWeights).real
    (actualBirthSurvival (f (lo p)).B (f (hi p)).B k)
  let x := fun p : P => (lo p : ℝ)
  let R := fun p : P => ε * birthScale m (x p) / birthWidth r m (x p)
  have hx (i : P) := birth_local_scaling r m k hkm (x i) ε K C₁ C₂ C₃ hε h₁ h₃ (hs m hm (lo i))
  have hlow (i : P) : δ ≤ R i := (hx i).1
  have hup (i : P) : R i ≤ ε * C₂ := (hx i).2.1
  have hnear (i : P) (t : Finset P) (ht : ∀ j ∈ t, |x j - x i| ≤ R i / 2) :
      ∑ j ∈ t, q * rate j ≤ D * R i := by
    rw [← Finset.mul_sum]
    apply (hx i).2.2 _ (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
    rw [← Finset.sum_coe_sort t rate]
    apply hloc m k hm hmk (lo i) (fun p : t => lo p) (fun p : t => hi p)
      (fun p => hord p) (fun p q hpq => hdis p q (fun h => hpq (Subtype.ext h)))
    intro p
    have hj := abs_le.mp (ht p p.property)
    have hu : (hi p : ℝ) - x p ≤ δ/2 := hstep p
    have hl : x p ≤ (hi p : ℝ) := hord p
    have hr := hlow i
    change |x p - x i| ≤ R i ∧ |(hi p : ℝ) - x i| ≤ R i
    rw [abs_le, abs_le]
    constructor <;> constructor <;> linarith only [hj.1, hj.2, hu, hl, hr, hδ]
  have hpad : 0 ≤ ε * C₂ := by positivity
  refine (mul_le_mul_of_nonneg_left hgrid hq.le).trans ?_
  change q * (∑ p : P, rate p) ≤ _
  rw [Finset.mul_sum]
  apply birth_finite_cover x R (fun p => q*rate p) D hD
    (fun i => hδ.trans_le (hlow i)) hnear Finset.univ (a-ε*C₂/4) (b+ε*C₂/4) (by linarith)
  intro i _
  have ha : a ≤ x i := (lo i).property.1
  have hb : x i ≤ b := (lo i).property.2
  constructor <;> linarith only [ha, hb, hup i]

/-- Global surviving-birth bound, uniform in the finite monotone grid.
The only local input is at the natural tilt radius of each center.
The proof uses a finite subdivision at each age, then a largest-radius
cover, and treats ages zero and one by exclusivity at the origin. -/
theorem birthGrid_power_of_local :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ) (z : ℕ → Icc a b), Monotone z → ∀ k : ℕ,
      (∑ j ∈ Finset.range n, (iid uniformWeights).real
        (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)) ≤
      C₀ * ((k:ℝ)+1)^(-(5:ℝ)/4) := by
  let C := 2 * (4*(4*C₁*C₃)^((1:ℝ)/4)*K/ε) * ((b + ε*C₂/4) - (a - ε*C₂/4))
  let C₀ := max C ((2:ℝ)^((5:ℝ)/4))
  refine ⟨C₀, lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro n z hz k
  have hq : 0 < ((k:ℝ)+1)^((5:ℝ)/4) := by positivity
  rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀' hq]
  by_cases hk : 2 ≤ k
  · exact (birthGrid_rescaled f hab r ε K C₁ C₂ C₃ hε hK h₁ h₂ h₃ hs hloc n z hz k hk).trans
      (le_max_left _ _)
  · have hk' : (k:ℝ)+1 ≤ 2 := by exact_mod_cast (show k+1 ≤ 2 by omega)
    refine (mul_le_of_le_one_right hq.le (birth_grid_le_one f n z hz k)).trans ?_
    exact (Real.rpow_le_rpow (by positivity) hk' (show (0:ℝ) ≤ 5/4 by norm_num)).trans
      (le_max_right _ _)

#print axioms birthGrid_power_of_local
end KpzJumpAudit.FiniteLPP
