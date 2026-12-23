import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
noncomputable section
open Real
namespace KpzJumpAudit.FiniteLPP

theorem max_ratio_record (A : ℕ → ℝ) (W : ℕ → ℕ)
    (hA : ∀ t, 0≤A t) (hW : ∀ t, 0<W t) (T : ℕ) :
    ∃ t ≤ T, A T^2/(W T:ℝ) ≤ A t^2/(W t:ℝ) ∧
      ∀ h≤t, A h^2/(W h:ℝ)≤ A t^2/(W t:ℝ) := by
  obtain ⟨t,ht,H⟩ := Finset.exists_max_image (Finset.range (T+1))
    (fun t => A t^2/(W t:ℝ)) ⟨T,by simp⟩
  have ht' : t≤T := by simpa [Nat.lt_succ_iff] using ht
  exact ⟨t,ht',H T (by simp),fun h hh => H h (by simp;omega)⟩

theorem record_ratio_hyp (A : ℕ → ℝ) (W : ℕ → ℕ)
    (hA : ∀ t, 0≤A t) (hW : ∀ t,0<W t) (t : ℕ)
    (ht : 0<A t)
    (H : ∀ h≤t,A h^2/(W h:ℝ)≤A t^2/(W t:ℝ)) :
    ∀ h≤t,0<h → (W h:ℝ)/W t ≥ 1*(A h/A t)^2 := by
  intro h hh _
  have hw : (0:ℝ)<W h := by exact_mod_cast hW h
  have hwt : (0:ℝ)<W t := by exact_mod_cast hW t
  have H' := (div_le_div_iff₀ hw hwt).mp (H h hh)
  rw [one_mul,div_pow]
  exact (div_le_div_iff₀ (sq_pos_of_pos ht) hwt).mpr (by nlinarith only [H'])

theorem ratio_sqrt_le (A W : ℝ) (hA : 0≤A) (hW : 0<W)
    (h : 1≤A^2/W) : √W≤A := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hA,by simpa using (le_div_iff₀ hW).mp h⟩

theorem reverse_record_aggregate (A : ℕ → ℝ) (W : ℕ → ℕ)
    (hA : ∀ t,0≤A t) (hW : ∀ t,0<W t)
    (A₀ K : ℝ) (hK : 0≤K)
    (H : ∀ t, A₀≤A t → 1≤A t^2/(W t:ℝ) →
      (∀ h≤t,0<h → (W h:ℝ)/W t ≥ 1*(A h/A t)^2) →
      A t≤K*√(W t:ℝ)) :
    ∀ T, A T^2≤(max 1 (max ((max 0 A₀)^2) (K^2)))*(W T:ℝ) := by
  intro T
  obtain ⟨t,ht,hcmp,hr⟩ := max_ratio_record A W hA hW T
  let C := max 1 (max ((max 0 A₀)^2) (K^2))
  have hw : (0:ℝ)<W t := by exact_mod_cast hW t
  have hwt : (0:ℝ)<W T := by exact_mod_cast hW T
  have hw1 : (1:ℝ)≤W t := by exact_mod_cast hW t
  have hc : 0≤C := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have htBound : A t^2/(W t:ℝ)≤C := by
    by_cases hratio : 1≤A t^2/(W t:ℝ)
    · have hs := ratio_sqrt_le _ _ (hA t) hw hratio
      have ha : 0<A t := (Real.sqrt_pos.2 hw).trans_le hs
      by_cases hlarge : A₀≤A t
      · have hab := H t hlarge hratio (record_ratio_hyp A W hA hW t ha hr)
        have hsq := pow_le_pow_left₀ (hA t) hab 2
        rw [mul_pow,Real.sq_sqrt hw.le] at hsq
        apply (div_le_iff₀ hw).mpr
        have hcK : K^2≤C := (le_max_right _ _).trans (le_max_right _ _)
        exact hsq.trans (mul_le_mul_of_nonneg_right hcK hw.le)
      · have hsmall : A t≤max 0 A₀ := (le_of_not_ge hlarge).trans (le_max_right _ _)
        have hsq := pow_le_pow_left₀ (hA t) hsmall 2
        have hca : (max 0 A₀)^2≤C := (le_max_left _ _).trans (le_max_right _ _)
        apply (div_le_iff₀ hw).mpr
        exact (hsq.trans hca).trans (by nlinarith only [mul_nonneg hc (show 0≤(W t:ℝ)-1 by linarith)])
    · exact (le_of_not_ge hratio).trans (le_max_left _ _)
  exact (div_le_iff₀ hwt).mp (hcmp.trans htBound)

#print axioms reverse_record_aggregate
end KpzJumpAudit.FiniteLPP
