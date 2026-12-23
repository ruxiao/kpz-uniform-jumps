import JumpTubeIndependentBand

set_option maxHeartbeats 1400000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

variable {a b c Bm : ℝ}

/-- Exact pathwise counting without assigning a random tilt to any
representative or assuming a density of the jump locations. -/
theorem TubeDyadicGroups.split_count {m L : ℕ} {J : Type*} [Fintype J]
    {lo hi : J → Icc a b} (G : TubeDyadicGroups c m L lo hi)
    (P : J → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) =
      ∑ t, ∑ i, (((G.S t i).filter P).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  exact G.split (fun j => if P j then (1:ℝ) else 0)

private theorem tube_dyadic_cap (P : TubeScales a b) {k m p : ℕ}
    (hk : 2*P.K ≤ (2:ℝ)^k) (hm : 2 ≤ m) (hp : m ≤ 2^p) (d : Icc a b) :
    tubeA d m ≤ (2:ℝ)^(p+k) := by
  have h₀ : 0 ≤ P.K := zero_le_one.trans P.hK
  have hm' : (m:ℝ) ≤ 2^p := by exact_mod_cast hp
  have h₂ : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
  calc
    _ ≤ tubeW d m := by unfold tubeW; nlinarith [tubeA_one d m]
    _ ≤ P.K*((m:ℝ)+1) := P.cap _ d.2 _ (by omega)
    _ ≤ P.K*(2*2^p) := mul_le_mul_of_nonneg_left (by linarith) h₀
    _ = 2*P.K*2^p := by ring
    _ ≤ 2^k*2^p := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by rw [pow_add, mul_comm]

private theorem tube_dyadic_size {k p : ℕ} {C n : ℝ}
    (hn : n ≤ C*2^(p+k)) (hp : C*2^k ≤ p) : n ≤ Real.exp (2*p) := by
  have hc := hp.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ C*2^k*2^p := hn.trans_eq (by rw [pow_add]; ring)
    _ ≤ Real.exp p * (Real.exp 1)^p :=
      mul_le_mul hc (pow_le_pow_left₀ (by norm_num) h₂ _) (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add, two_mul]

private theorem tube_band_union {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (p k r : ℕ) {D D' : ℝ} (hD : 0 < D)
    (hD' : D*((k:ℝ)+1) ≤ D') (Y : Fin (p+k+1) → Ω → ℝ)
    (h : ∀ t, μ.real {ω | D*((p:ℝ)+1)^r ≤ Y t ω} ≤ 3*Real.exp (-(p:ℝ))) :
    μ.real {ω | D'*((p:ℝ)+1)^(r+1) ≤ ∑ t, Y t ω} ≤
      (6*((k:ℝ)+1))*Real.exp (-(1/2:ℝ)*p) := by
  let A := fun t => {ω | D*((p:ℝ)+1)^r ≤ Y t ω}
  have hsize : ((p+k+1:ℕ):ℝ) ≤ ((k:ℝ)+1)*(p+1) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) p)]
  have hs : {ω | D'*((p:ℝ)+1)^(r+1) ≤ ∑ t, Y t ω} ⊆ ⋃ t, A t := by
    intro ω hω
    by_contra hn
    have hlt (t) : Y t ω < D*((p:ℝ)+1)^r :=
      lt_of_not_ge fun ht => hn (Set.mem_iUnion.mpr ⟨t, ht⟩)
    apply (show D'*((p:ℝ)+1)^(r+1) ≤ ∑ t, Y t ω from hω).not_gt
    calc
      _ < ∑ _ : Fin (p+k+1), D*((p:ℝ)+1)^r :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => hlt t
      _ = ((p+k+1:ℕ):ℝ)*(D*((p:ℝ)+1)^r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (((k:ℝ)+1)*(p+1))*(D*((p:ℝ)+1)^r) :=
        mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = (D*((k:ℝ)+1))*((p:ℝ)+1)^(r+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD' (by positivity)
  have h₁ : (p:ℝ)+1 ≤ 2 * Real.exp ((p:ℝ)/2) := by
    linarith [Real.add_one_le_exp ((p:ℝ)/2)]
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun t _ => h t)).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hsize.trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) (by positivity : 0 ≤ 3*Real.exp (-(p:ℝ)))).trans_eq ?_
  rw [show -(1/2:ℝ)*p = (p:ℝ)/2 + -(p:ℝ) by ring, Real.exp_add]
  ring

/-- Combine all amplitude bands for an age window. A fixed offset in
the number of bands works for the entire compact slope interval. -/
theorem tubeAgeGridTail_of_band (f : ∀ d : Icc a b, UniformTilt Bm d)
    (hab : a ≤ b) (hc : 0 < c) (h : TubeBandTail f c) : TubeAgeGridTail f := by
  obtain ⟨P⟩ := uniform_tube_scales a b hab
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2*P.K) (by norm_num : (1:ℝ) < 2)
  obtain ⟨p₀, r, D, hD, hband⟩ := h
  let C := 4*(b-a)/c+1
  let D' := D*((k:ℝ)+1) + 4*2^k/c
  have hD' : 0 < D' := by unfold D'; positivity
  obtain ⟨p₁, hp₁⟩ := exists_nat_gt (C*2^k)
  refine ⟨max p₀ p₁, r+1, D', 6*((k:ℝ)+1), 1/2, hD', by positivity, by norm_num, ?_⟩
  intro p hp m hm hmp J _ lo hi hord hdis hstep
  have ht (j : J) : (hi j:ℝ)-lo j ≤ c/(4*2^(p+k)) := by
    refine (hstep j).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
    have hd : 4*2^k/c ≤ D'+1 :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ D*((k:ℝ)+1))).trans
        (le_add_of_nonneg_right zero_le_one)
    have hd' := (div_le_iff₀ hc).mp hd
    linarith only [mul_le_mul_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ 2^p)]
  obtain ⟨G⟩ := tubeDyadicGroups_nonempty lo hi hab hc hord ht
    (tube_dyadic_cap P hk.le hm hmp)
  have hN (t) : (G.N t:ℝ) ≤ Real.exp (2*(p:ℝ)) :=
    tube_dyadic_size (k := k) (p := p) (C := C) (G.size t)
      (hp₁.le.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hp)))
  let E := fun j => ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)
  let Y := fun t ω => ∑ i, (((G.S t i).filter fun j => ω ∈ E j).card : ℝ)
  have he (ω) : ((Finset.univ.filter fun j => ω ∈ E j).card : ℝ) = ∑ t, Y t ω :=
    G.split_count (fun j => ω ∈ E j)
  change (LPP.iid LPP.uniformWeights).real {ω | D'*((p:ℝ)+1)^(r+1) ≤
    ((Finset.univ.filter fun j => ω ∈ E j).card : ℝ)} ≤ _
  simp_rw [he]
  exact tube_band_union _ p k r hD (le_add_of_nonneg_right (by positivity)) Y
    (fun t => hband p (le_trans (le_max_left _ _) hp) m hm hmp lo hi hord hdis _ G t (hN t))

#print axioms TubeDyadicGroups.split_count
#print axioms tubeAgeGridTail_of_band
end KpzJumpAudit.FiniteLPP
