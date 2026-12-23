import JumpUniformPathExp

noncomputable section
open Classical MeasureTheory Set Real ProbabilityTheory LPP LPP.Shape LPP.Landscape
namespace KpzJumpAudit

def uniformShapeCap : ℝ := 1 - Real.log 2 / 4

theorem uniformShapeCap_lt_one : uniformShapeCap < 1 := by
  unfold uniformShapeCap
  have h := Real.log_pos (show (1:ℝ)<2 by norm_num)
  linarith

theorem uniform_meanPassage_gap {x y : Site} (h : x ≤ y) (hn : 0 < layer y-layer x) :
    meanPassage uniformWeights h ≤ ((layer y-layer x : ℤ):ℝ)*uniformShapeCap := by
  let n := ((layer y-layer x : ℤ):ℝ)
  let L := meanPassage uniformWeights h
  let A := Real.exp (4*(L-n))
  let S (p : LPP.Path x y) (ω : Site → ℝ) := Real.exp (4*(p.departure ω-n))
  letI := Fintype.ofFinite (LPP.Path x y)
  have hlen (p : LPP.Path x y) : (p.length:ℝ)=n := by
    dsimp [n]
    exact_mod_cast p.length_eq
  have hS (p : LPP.Path x y) : Integrable (S p) (iid uniformWeights) := by
    refine Integrable.of_mem_Icc 0 1 ((p.measurable_departure.sub_const n).const_mul 4 |>.exp |>.aemeasurable) ?_
    filter_upwards [uniform_conditionB.ae_weights] with ω hω
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
      change 4*(p.departure ω-n) ≤ 0; rw [← hlen p]; linarith [(p.departure_mem_Icc hω).2])⟩
  have hE (p : LPP.Path x y) : (∫ ω, S p ω ∂iid uniformWeights) ≤ Real.exp (-(n*Real.log 4)) := by
    have H := uniform_path_exp p
    rw [show (1/4:ℝ)^p.length = Real.exp (-(n*Real.log 4)) from ?_] at H
    · simpa only [S, ← hlen p] using H
    · rw [show -(n * Real.log 4) = (p.length : ℝ) * (-Real.log 4) by rw [hlen]; ring, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<4), one_div]
  have hL : Integrable (fun ω => passage ω h - L) (iid uniformWeights) := (uniform_conditionB.integrable_passage h).sub (integrable_const L)
  have hA : A ≤ (Nat.card (LPP.Path x y):ℝ) * Real.exp (-(n*Real.log 4)) := by
    calc
      A = ∫ ω, (4*(passage ω h-L)+1)*A ∂iid uniformWeights := by
        rw [integral_mul_const, integral_add (hL.const_mul 4) (integrable_const _),
          integral_const_mul, integral_sub (uniform_conditionB.integrable_passage h) (integrable_const _)]
        simp [L, meanPassage]
      _ ≤ ∫ ω, ∑ p : LPP.Path x y, S p ω ∂iid uniformWeights := by
        refine integral_mono (((hL.const_mul 4).add (integrable_const _)).mul_const A)
          (integrable_finsetSum _ (fun p _ => hS p)) fun ω => ?_
        obtain ⟨p,hp⟩ := exists_geodesic ω h
        calc
          _ ≤ Real.exp (4*(passage ω h-L))*A :=
            mul_le_mul_of_nonneg_right (add_one_le_exp _) (Real.exp_pos _).le
          _ = S p ω := by
            unfold S A
            rw [← Real.exp_add,hp]
            congr 1
            ring
          _ ≤ ∑ q : LPP.Path x y, S q ω :=
            Finset.single_le_sum (f := fun q => S q ω) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ p)
      _ ≤ ∑ _ : LPP.Path x y, Real.exp (-(n*Real.log 4)) := by
        rw [integral_finsetSum _ (fun p _ => hS p)]
        exact Finset.sum_le_sum fun p _ => hE p
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have hn' : 0<n := Int.cast_pos.mpr hn
  have hc := LPP.Path.card_le_exp_binEntropy h hn
  have hc' : (Nat.card (LPP.Path x y):ℝ) ≤ Real.exp (n*Real.log 2) :=
    hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two hn'.le))
  have HA := hA.trans (mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le)
  rw [← Real.exp_add] at HA
  have HH := Real.exp_le_exp.mp HA
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  rw [hlog] at HH
  unfold uniformShapeCap
  change L ≤ n*(1-Real.log 2/4)
  linarith

theorem uniform_diagonal_shape_gap :
    simplex uniformWeights (1/2) ≤ uniformShapeCap := by
  have hμ := uniform_conditionB
  let u : Site := (1,1)
  have hu : 0 ≤ u := by constructor <;> norm_num [u]
  have hs : g uniformWeights hu ≤ 2*uniformShapeCap := by
    apply (shape_isLUB hμ hu).2
    rintro _ ⟨k,hk,rfl⟩
    have hk' : (0:ℝ)<k := Nat.cast_pos.mpr hk
    have hl : layer (k • u)-layer 0=(k:ℤ)*2 := by simp [layer,u,nsmul_eq_mul]; ring
    have H := uniform_meanPassage_gap (nsmul_nonneg hu k) (by rw [hl]; exact mul_pos (by exact_mod_cast hk) (by norm_num))
    rw [hl,Int.cast_mul,Int.cast_natCast] at H
    rw [div_le_iff₀ hk']
    exact H.trans_eq (by push_cast; ring)
  have hd := diagonal_lattice hμ
  change g uniformWeights hu = 2*simplex uniformWeights (1/2) at hd
  linarith

#print axioms uniform_diagonal_shape_gap
end KpzJumpAudit
