import JumpBalancedPartition
import JumpUniformScaleTimeShared

noncomputable section
open Finset
namespace KpzJumpAudit

theorem balancedCut_length_le (n k j : ℕ) (hk : 0<k) (hj : j<k) :
    balancedCut n k (j+1)-balancedCut n k j≤n := by
  have h := balancedCut_mono n k (show j+1≤k by omega)
  rw [balancedCut_last n k hk] at h
  omega

theorem balancedCut_ratio (n k j : ℕ) (hk : 0<k) (hkn : k≤n) :
    let m := balancedCut n k (j+1)-balancedCut n k j
    0<m ∧ (n:ℝ)/m≤2*k := by
  let m := balancedCut n k (j+1)-balancedCut n k j
  let h := n/k
  have hh : 0<h := Nat.div_pos hkn hk
  have hm : h≤m := (balancedCut_slice n k j).1
  have hm' : 0<m := hh.trans_le hm
  have hmod := Nat.mod_lt n hk
  have hdiv := Nat.mod_add_div n k
  have hmul : k≤k*h := by simpa using Nat.mul_le_mul_left k (show 1≤h by omega)
  have hkm := Nat.mul_le_mul_left k hm
  change n%k+k*h=n at hdiv
  have htwo : n≤2*k*m := by nlinarith only [hmod,hdiv,hmul,hkm]
  refine ⟨hm',?_⟩
  apply (div_le_iff₀ (by exact_mod_cast hm' : (0:ℝ)<m)).mpr
  exact_mod_cast htwo

/-- At the l^4 balanced strips, width and amplitude are bounded below
at the precise scales needed by §17. This is a direct consequence
of the actual time ratios, without an exponent assumption. -/
theorem ancestor_slice_scales (A : ℕ→ℝ) (W : ℕ→ℝ) (D E : ℝ)
    (hD : 0<D) (hE : 0<E) (hA : ∀ n,0<A n) (hW : ∀ n,0≤W n)
    (HR : ∀ h T : ℕ,0<h→h≤T→ W T≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (n l j : ℕ) (hl : 0<l) (hkn : l^4≤n) (hj : j<l^4) :
    let m := balancedCut n (l^4) (j+1)-balancedCut n (l^4) j
    A n≤2*E*(l:ℝ)^2*A m ∧ W n≤2*D*(l:ℝ)^4*W m := by
  let m := balancedCut n (l^4) (j+1)-balancedCut n (l^4) j
  have hk : 0<l^4 := Nat.pow_pos hl
  obtain ⟨hm,hR⟩ := balancedCut_ratio n (l^4) j hk hkn
  change 0<m at hm
  change (n:ℝ)/m≤2*(l^4:ℕ) at hR
  have hcast : ((l^4:ℕ):ℝ)=(l:ℝ)^4 := by push_cast;ring
  rw [hcast] at hR
  have hmn : m≤n := balancedCut_length_le n (l^4) j hk hj
  obtain ⟨hw,ha⟩ := HR m n hm hmn
  have hsq : Real.sqrt ((n:ℝ)/m)≤2*(l:ℝ)^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hR,show 0≤(l:ℝ)^4 by positivity]
  refine ⟨ha.trans ?_,hw.trans ?_⟩
  · have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hE.le) (hA m).le
    exact H.trans_eq (by ring)
  · have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hD.le) (hW m)
    calc
      _=D*((n:ℝ)/m)*W m := by ring
      _≤D*(2*(l:ℝ)^4)*W m := H
      _=2*D*(l:ℝ)^4*W m := by ring

#print axioms ancestor_slice_scales
end KpzJumpAudit
