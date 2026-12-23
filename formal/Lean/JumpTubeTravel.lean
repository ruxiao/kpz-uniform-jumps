import JumpTubeTraceError
import JumpTubeIntersection
import JumpTubeAgreementDirection

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def traceBad {Bm e : ℝ} (f : UniformTilt Bm e) (t x : ℤ) (m : ℕ) (κ D z : ℝ) :
    Set Environment :=
  {ω | ∃ k : ℕ, D * z * (max 1 ((k:ℝ)/m))^κ * tubeW e k < traceError f t x k ω}

namespace TubeScales
variable {a b : ℝ} (P : TubeScales a b)

def Wratio : ℝ := P.K * (P.T₀+1)
def spread (D : ℝ) : ℝ := D * (P.K*P.Wratio) + P.K^2

theorem Kpos : 0 < P.K := zero_lt_one.trans_le P.hK
theorem Wratio_bound : P.K ≤ P.Wratio :=
  le_mul_of_one_le_right P.Kpos.le (by simp)
theorem Wratio_pos : 0 < P.Wratio := P.Kpos.trans_le P.Wratio_bound
theorem spread_pos {D : ℝ} (hD : 0 < D) : 0 < P.spread D := by
  have hk := P.Kpos
  have hw := P.Wratio_pos
  unfold spread
  positivity

theorem Wcompare {d e : ℝ} (hd : d ∈ Icc a b) (he : e ∈ Icc a b)
    {m t : ℕ} (ht : 0 < t) (hm : t ≤ m) (h : |e-d| ≤ P.δ/tubeA d m) :
    tubeW e t ≤ P.Wratio*tubeW d t := by
  by_cases hT : P.T₀ ≤ t
  · have h' := h.trans (div_le_div_of_nonneg_left P.hδ.le (tubeA_pos d t) (tubeA_mono d hm))
    exact (P.inverse d hd e he t ht hT h').2.trans
      (mul_le_mul_of_nonneg_right P.Wratio_bound (tubeW_pos _ _).le)
  · refine (P.cap e he t ht).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr (le_of_not_ge hT)) le_rfl) P.Kpos.le).trans
      (le_mul_of_one_le_right P.Wratio_pos.le (tubeW_one _ _))

theorem Wdrift {d : ℝ} (hd : d ∈ Icc a b) {m t : ℕ} (ht : 0 < t) (hm : t ≤ m) :
    tubeW d m/m ≤ P.K*(tubeW d t/t) := by
  have hp : 0 < m := by omega
  have h₁ : (1:ℝ) ≤ (m:ℝ)/t :=
    (le_div_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hm)
  have hk := P.Kpos
  have hw := tubeW_pos d t
  calc
    _ ≤ P.K*((m:ℝ)/t)^(1-P.κ)*tubeW d t/m := by
      exact div_le_div_of_nonneg_right (P.growth d hd t m ht hm) (by positivity)
    _ ≤ P.K*((m:ℝ)/t)^((1:ℝ))*tubeW d t/m := by
      gcongr
      exact sub_le_self _ P.hκ.le
    _ = _ := by rw [Real.rpow_one]; field_simp

theorem Wtravel {d e : ℝ} (hd : d ∈ Icc a b) (he : e ∈ Icc a b)
    {k s m : ℕ} (hk : 0 < k) (hs : k ≤ s) (hm : 0 < m)
    (h : |e-d| ≤ P.δ/tubeA d m) :
    let t := min s m
    (max 1 ((k:ℝ)/m))^P.κ * tubeW e k ≤ (P.K*P.Wratio)*(s*(tubeW d t/t)) := by
  intro t
  have ht : 0 < t := by unfold t; omega
  have h₀ : t ≤ m := min_le_right _ _
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hw := P.Wcompare hd he ht h₀ h
  have hW := tubeW_pos d t
  have hK := P.Kpos
  have hr := P.Wratio_pos
  rcases le_total k m with hkm | hmk
  · rw [max_eq_left ((div_le_iff₀ (by positivity : (0:ℝ)<m)).mpr
      (by rw [one_mul];exact_mod_cast hkm)), Real.one_rpow,one_mul]
    have hlt : tubeW d t ≤ s*(tubeW d t/t) := by
      calc
        _ = (t:ℝ)*(tubeW d t/t) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
    exact (tubeW_mono e (le_min hs hkm)).trans (hw.trans (mul_le_mul
      (le_mul_of_one_le_left hr.le P.hK) hlt hW.le (by positivity)))
  · have htm : t = m := min_eq_right (hmk.trans hs)
    rw [htm] at hw hW ⊢
    have hq : (1:ℝ) ≤ (k:ℝ)/m :=
      (le_div_iff₀ (by positivity)).mpr (by rw [one_mul];exact_mod_cast hmk)
    rw [max_eq_right hq]
    let q := (k:ℝ)/m
    have hq' : 0 < q := zero_lt_one.trans_le hq
    calc
      _ ≤ q^P.κ * (P.K*q^(1-P.κ)*tubeW e m) :=
        mul_le_mul_of_nonneg_left (P.growth e he m k hm hmk) (by positivity)
      _ = P.K*(q^P.κ*q^(1-P.κ))*tubeW e m := by ring
      _ ≤ P.K*q*(P.Wratio*tubeW d m) := by
        rw [← Real.rpow_add hq',add_sub_cancel,Real.rpow_one]
        gcongr
      _ = P.K*P.Wratio*(k*(tubeW d m/m)) := by unfold q;ring
      _ ≤ _ := by gcongr

#print axioms Wtravel
#print axioms Wdrift
end TubeScales
end KpzJumpAudit.FiniteLPP
