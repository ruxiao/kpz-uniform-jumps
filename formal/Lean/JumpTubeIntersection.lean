import JumpTubeScales
import JumpTubeAgreementGeometry

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def tubeRadius (d : ℝ) (m : ℕ) (R : ℝ) (s : ℕ) : ℝ :=
  R * s * tubeW d (min s m) / (min s m:ℕ)

def pastTube (d : ℝ) (m h : ℕ) (R : ℝ) : Set LPP.Site :=
  {z | ∃ s : ℕ, h ≤ s ∧ ∃ x : ℤ, z = -(LPP.site x (-(s:ℤ))) ∧
    |(x:ℝ) + uniformContact d * s| ≤ tubeRadius d m R s}

theorem pastTube_convex (d : ℝ) (m h : ℕ) (R : ℝ) : TubeConvex (pastTube d m h R) := by
  rintro t i j k hij hjk ⟨s,hs,x,hx,hx'⟩ ⟨u,hu,y,hy,hy'⟩
  simp only [neg_inj,LPP.site,Prod.mk.injEq] at hx hy
  obtain ⟨rfl,h₁⟩ := hx
  obtain ⟨rfl,h₂⟩ := hy
  have ht : t = -(s:ℤ) := by omega
  have he : u = s := by omega
  subst u
  refine ⟨s,hs,j,by rw [ht],abs_le.mpr ⟨?_,?_⟩⟩
  · exact (abs_le.mp hx').1.trans (add_le_add (by exact_mod_cast hij) le_rfl)
  · exact le_trans (add_le_add (by exact_mod_cast hjk) le_rfl) (abs_le.mp hy').2

theorem pastTube_meet {d e R : ℝ} {m h k : ℕ} (hh : 0 < h) (hm : h ≤ m)
    (hk : k ≤ m) (hov : ¬Disjoint (pastTube d m h R) (pastTube e m k R)) :
    ∃ n : ℕ, h ≤ n ∧ k ≤ n ∧
      |uniformContact e - uniformContact d| ≤ R*(tubeW d n + tubeW e n)/n := by
  obtain ⟨_,⟨s,hs,x,rfl,hx⟩,u,hu,y,hy,hy'⟩ := Set.not_disjoint_iff.mp hov
  simp only [neg_inj,LPP.site,Prod.mk.injEq] at hy
  obtain ⟨rfl,h₁⟩ := hy
  have he : u=s := by omega
  subst u
  let n := min s m
  have hn : 0 < n := by dsimp [n];omega
  refine ⟨n,le_min hs hm,le_min hu hk,?_⟩
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hh.trans_le hs
  apply le_of_mul_le_mul_right _ hs'
  rw [← abs_of_pos hs',← abs_mul,abs_of_pos hs']
  have hz := abs_sub_le ((x:ℝ)+uniformContact e*s) 0 ((x:ℝ)+uniformContact d*s)
  rw [sub_zero,zero_sub,abs_neg] at hz
  rw [show (uniformContact e - uniformContact d)*(s:ℝ) =
      (x+uniformContact e*s) - (x+uniformContact d*s) by ring]
  refine (hz.trans (add_le_add hy' hx)).trans_eq ?_
  unfold tubeRadius n
  ring

variable {a b : ℝ} (P : TubeScales a b)

theorem TubeScales.shrink (d : ℝ) (hd : d ∈ Icc a b)
    {R : ℝ} (hR : 0 < R) (q t n : ℕ) (hq : 0 < q) (ht : 0 < t)
    (htn : q*t ≤ n) (hsize : 2*R*P.K ≤ P.c * (q:ℝ)^P.κ) :
    2*R*tubeW d n/n ≤ P.c*tubeW d t/t := by
  have htn' : t ≤ n := le_trans (Nat.le_mul_of_pos_left _ hq) htn
  have hn : 0 < n := ht.trans_le htn'
  let z := (n:ℝ)/t
  have hz : 0 < z := by unfold z; positivity
  have hqz : (q:ℝ) ≤ z := (le_div_iff₀ (by positivity : (0:ℝ)<t)).mpr (by exact_mod_cast htn)
  have ha : 2*R*P.K ≤ P.c*z^P.κ := hsize.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hqz P.hκ.le) P.hc.le)
  have hw := tubeW_pos d t
  calc
    _ ≤ 2*R*(P.K*z^(1-P.κ)*tubeW d t)/n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (P.growth d hd t n ht htn') (by positivity)) (by positivity)
    _ = 2*R*P.K * (z^(1-P.κ)*tubeW d t/n) := by ring
    _ ≤ P.c*z^P.κ * (z^(1-P.κ)*tubeW d t/n) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = P.c*tubeW d t/t := by
      rw [show P.c*z^P.κ * (z^(1-P.κ)*tubeW d t/n) =
          P.c*(z^P.κ*z^(1-P.κ))*tubeW d t/n by ring,← Real.rpow_add hz,
          add_sub_cancel,Real.rpow_one]
      unfold z
      field_simp

#print axioms pastTube_convex
#print axioms pastTube_meet
#print axioms TubeScales.shrink
end KpzJumpAudit.FiniteLPP
