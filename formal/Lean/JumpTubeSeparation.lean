import JumpTubeIntersection

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {a b : ℝ} (P : TubeScales a b)

theorem TubeScales.bound_pair {d e R : ℝ} (hd : d ∈ Icc a b) (he : e ∈ Icc a b)
    {n t q : ℕ} (hR : 0 < R) (hq : 0 < q) (ht : 0 < t) (hT : P.T₀ ≤ t)
    (hsize : 2*R*P.K ≤ P.c * (q:ℝ)^P.κ)
    (htn : q*t ≤ n) (hnt : n ≤ 2*q*t)
    (hv : |uniformContact e - uniformContact d| ≤ 2*R*tubeW d n/n) :
    ∀ x ∈ Icc a b, x = d ∨ x = e →
      (e-d)^2 * tubeW x n ≤ 2*P.K^4*q := by
  have hK : 0 < P.K := zero_lt_one.trans_le P.hK
  have htn' : t ≤ n := le_trans (Nat.le_mul_of_pos_left _ hq) htn
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hsmall := hv.trans (P.shrink d hd hR q t n hq ht htn hsize)
  obtain ⟨hgap,hW⟩ := P.near d hd e he t ht hT hsmall
  have ha := tubeA_pos d t
  have hgap' : (e-d)^2*tubeW d t ≤ P.K^2 := by
    rw [tubeW,← mul_pow,← sq_abs,abs_mul,abs_of_pos ha]
    exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ ha).mp hgap) _
  intro x hx hx'
  have hxw : tubeW x t ≤ P.K*tubeW d t := by
    rcases hx' with rfl | rfl
    · exact le_mul_of_one_le_left (tubeW_pos _ _).le P.hK
    · exact hW
  have htq : ((n:ℝ)/t)^(1-P.κ) ≤ 2*q := by
    have hz : (1:ℝ) ≤ (n:ℝ)/t := (le_div_iff₀ ht').mpr (by
      rw [one_mul]; exact_mod_cast htn')
    refine (Real.rpow_le_rpow_of_exponent_le hz
      (show 1-P.κ ≤ 1 by linarith [P.hκ])).trans ?_
    rw [Real.rpow_one,div_le_iff₀ ht']
    exact_mod_cast hnt
  have hw := tubeW_pos d t
  have hxw' := tubeW_pos x t
  calc
    _ ≤ (e-d)^2 * (P.K*((n:ℝ)/t)^(1-P.κ)*tubeW x t) :=
      mul_le_mul_of_nonneg_left (P.growth x hx t n ht htn') (sq_nonneg _)
    _ ≤ (e-d)^2 * (P.K*(2*q)*(P.K*tubeW d t)) := by gcongr
    _ = (2*P.K^2*q)*((e-d)^2*tubeW d t) := by ring
    _ ≤ (2*P.K^2*q)*P.K^2 := by gcongr
    _ = _ := by ring

/-- The later cutoff alone suffices, regardless of which tube has larger
width at their putative intersection. -/
theorem TubeScales.disjoint {d e R : ℝ} (hd : d ∈ Icc a b) (he : e ∈ Icc a b)
    {q m h k : ℕ} (hR : 0 < R) (hq : 0 < q)
    (hsize : 2*R*P.K ≤ P.c * (q:ℝ)^P.κ) (hh : q*(P.T₀+1) ≤ h)
    (hm : h ≤ m) (hk : k ≤ m)
    (hdist : 2*P.K^4*q < (e-d)^2 * tubeW d h) :
    Disjoint (pastTube d m h R) (pastTube e m k R) := by
  by_contra hn
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  obtain ⟨n,hr,_,hv⟩ := pastTube_meet hh' hm hk hn
  let t := n/q
  have ht : P.T₀+1 ≤ t := (Nat.le_div_iff_mul_le hq).mpr
    (by rw [mul_comm];exact hh.trans hr)
  have htn : q*t ≤ n := Nat.mul_div_le _ _
  have hnt : n ≤ 2*q*t := by
    have h₁ : n < q*t+q := by
      have hdiv : n%q + q*t = n := Nat.mod_add_div n q
      have hmod := Nat.mod_lt n hq
      omega
    have h₂ := Nat.mul_le_mul_left q (show 1 ≤ t by omega)
    nlinarith only [h₁,h₂]
  apply hdist.not_ge
  refine (mul_le_mul_of_nonneg_left (tubeW_mono d hr) (sq_nonneg _)).trans ?_
  rcases le_total (tubeW e n) (tubeW d n) with h | h
  · refine P.bound_pair hd he hR hq (by omega) (by omega) hsize htn hnt
      (hv.trans (div_le_div_of_nonneg_right ?_ (by positivity))) d hd (Or.inl rfl)
    linarith only [mul_le_mul_of_nonneg_left h hR.le]
  · rw [← neg_sub d e, neg_sq]
    rw [abs_sub_comm] at hv
    refine P.bound_pair he hd hR hq (by omega) (by omega) hsize htn hnt
      (hv.trans (div_le_div_of_nonneg_right ?_ (by positivity))) d hd (Or.inr rfl)
    linarith only [mul_le_mul_of_nonneg_left h hR.le]

#print axioms TubeScales.bound_pair
#print axioms TubeScales.disjoint
end KpzJumpAudit.FiniteLPP
