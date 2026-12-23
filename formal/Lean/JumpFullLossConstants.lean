import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
open Set
namespace KpzJumpAudit.FiniteLPP

/-- There is a deterministic corridor and simultaneous tail threshold
for which a union of the O(L) normalized strip failures has mass ≤1/2. -/
theorem choose_loss_corridor (κ rate B : ℝ) (hκ : 0<κ) (hrate : 0<rate) (hB : 1≤B) :
    ∃ L : ℕ, ∃ z : ℝ, 1≤z ∧ z+B≤κ*L ∧
      (2*(L:ℝ)+1)*(300*Real.exp (-rate*z))≤1/2 := by
  let c := rate*κ/2
  have hc : 0<c := by unfold c;positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (max (2*B/κ) (max 1 (3600/c^2)))
  have h1 : 2*B/κ≤L := (le_max_left _ _).trans hL.le
  have h2 : 1≤(L:ℝ) := (le_max_left 1 _).trans ((le_max_right _ _).trans hL.le)
  have h3 : 3600/c^2≤(L:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hL.le)
  let z := κ*L/2
  have hB' := (div_le_iff₀ hκ).mp h1
  have hz : 1≤z := by unfold z;nlinarith
  have hzB : z+B≤κ*L := by unfold z;nlinarith
  have hC : rate*z=c*L := by unfold z c;ring
  have he := Real.pow_div_factorial_le_exp (c*(L:ℝ)) (show 0≤c*(L:ℝ) by positivity) 2
  norm_num at he
  have hlin : 2*(2*(L:ℝ)+1)*300≤(c*(L:ℝ))^2/2 := by
    have h4 := (div_le_iff₀ (sq_pos_of_pos hc)).mp h3
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0≤(L:ℝ) by positivity)
    nlinarith only [h2,h5]
  refine ⟨L,z,hz,hzB,?_⟩
  have hpos := Real.exp_pos (rate*z)
  rw [show -rate*z=-(rate*z) by ring,Real.exp_neg]
  have hh : 2*(2*(L:ℝ)+1)*300≤Real.exp (rate*z) := by rw [hC];exact hlin.trans he
  rw [← mul_assoc,← div_eq_mul_inv]
  exact (div_le_iff₀ hpos).mpr (by nlinarith only [hh])

/-- Choose a square number of repeated windows; the elementary
sqrt(T/h) time ratio suffices for a macroscopic loss. -/
theorem choose_loss_count (D E B z : ℝ) (hD : 0<D) (hE : 0<E) (hB : 1≤B) (hz : 1≤z) :
    ∃ k : ℕ, 0<k ∧ ∀ (T : ℕ), k≤T →
      let h := T/k
      0<h ∧ h≤T ∧ k*h≤T ∧ (T:ℝ)/h≤2*k ∧
      ∀ (A a w W : ℝ), 0<a → 0<w →
        A≤E*Real.sqrt ((T:ℝ)/h)*a → W≤D*(T:ℝ)/h*w →
        (B+2*z)*A<(k:ℝ)*a/8 ∧ W≤2*D*k*w := by
  obtain ⟨s,hs⟩ := exists_nat_gt (max 1 (16*E*(B+2*z)))
  have hs' : (0:ℝ)<s := lt_of_le_of_lt (by simp) hs
  have hsN : 0<s := by exact_mod_cast hs'
  let k := s*s
  have hk : 0<k := Nat.mul_pos hsN hsN
  refine ⟨k,hk,?_⟩
  intro T hT
  dsimp only
  let h := T/k
  have hh : 0<h := Nat.div_pos hT hk
  have hhT : h≤T := Nat.div_le_self _ _
  have hkh : k*h≤T := by
    have h0 := Nat.div_mul_le_self T k
    simpa [h,Nat.mul_comm] using h0
  have hmod := Nat.mod_lt T hk
  have hdiv := Nat.mod_add_div T k
  have htwo : T≤2*k*h := by
    have h1 : k≤k*h := by simpa using Nat.mul_le_mul_left k (show 1≤h by omega)
    change T%k+k*h=T at hdiv
    nlinarith only [h1,hmod,hdiv]
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have htwo' : (T:ℝ)/h≤2*k := by
    apply (div_le_iff₀ hh').mpr
    exact_mod_cast htwo
  refine ⟨hh,hhT,hkh,htwo',?_⟩
  intro A a w W ha hw hA hW
  have hsqrt : Real.sqrt ((T:ℝ)/h)≤2*s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hkk : (k:ℝ)=(s:ℝ)^2 := by unfold k;push_cast;ring
    rw [hkk] at htwo'
    nlinarith only [htwo',sq_nonneg (s:ℝ)]
  have hbig : 16*E*(B+2*z)<s := lt_of_le_of_lt (le_max_right _ _) hs
  have hmul : (B+2*z)*A≤(B+2*z)*(E*(2*s)*a) := by
    exact mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt hE.le) ha.le)) (by linarith)
  have hsquare : (k:ℝ)=(s:ℝ)^2 := by unfold k;push_cast;ring
  have hstrict := mul_lt_mul_of_pos_right hbig (show 0<(s:ℝ)*a by positivity)
  constructor
  · rw [hsquare]
    nlinarith only [hmul,hstrict]
  · have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwo' hD.le) hw.le
    calc
      W≤D*(T:ℝ)/(h:ℝ)*w := hW
      _=D*((T:ℝ)/(h:ℝ))*w := by ring
      _≤D*(2*(k:ℝ))*w := hbound
      _=2*D*(k:ℝ)*w := by ring

#print axioms choose_loss_corridor
#print axioms choose_loss_count
end KpzJumpAudit.FiniteLPP
