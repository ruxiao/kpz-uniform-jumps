import JumpAncestorScalePartition
import JumpLossWindowCover

noncomputable section
namespace KpzJumpAudit.FiniteLPP

/-- A single integer coefficient yields at most Q l^5 spatial bins
in each time strip, using only the proven time-width ratio. -/
theorem choose_ancestor_bins (D : ℝ) (hD : 0<D) (L : ℕ) :
    ∃ Q : ℕ,0<Q ∧ ∀ (l W w : ℕ),0<l→0<w→
      (W:ℝ)≤2*D*(l:ℝ)^4*w→
        (2*(L*l)+1)*W+2≤(Q*l^5)*w := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((2*(L:ℝ)+1)*2*D+2)
  have hq : 0<Q := by
    exact_mod_cast ((show (0:ℝ)≤(2*(L:ℝ)+1)*2*D+2 by positivity).trans_lt hQ)
  refine ⟨Q,hq,?_⟩
  intro l W w hl hw hW
  have hl' : (1:ℝ)≤l := by exact_mod_cast hl
  have hw' : (1:ℝ)≤w := by exact_mod_cast hw
  have hℓ : 0≤(l:ℝ)^5 := by positivity
  have hL : 2*(L:ℝ)*l+1≤(2*(L:ℝ)+1)*l := by linarith only [hl']
  have h1 := mul_le_mul hL hW (by positivity) (by positivity : 0≤(2*(L:ℝ)+1)*l)
  have h2 : (2*(L:ℝ)*l+1)*W≤((2*(L:ℝ)+1)*2*D)*(l:ℝ)^5*w := by
    exact h1.trans_eq (by ring)
  have h3 := mul_le_mul_of_nonneg_right hQ.le (show 0≤(l:ℝ)^5*w by positivity)
  have h4 : (1:ℝ)≤(l:ℝ)^5*w := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl') hw'
  exact_mod_cast (show (2*((L:ℝ)*l)+1)*W+2≤(Q:ℝ)*l^5*w by
    nlinarith only [h2,h3,h4])

/-- Exact natural-index bin for any lattice start covered by a
padded moving window. The anchor is independent of the environment. -/
theorem ancestor_bin_at (i W L w q t : ℕ) (v : ℝ)
    (hv : 0≤v ∧ v≤1) (hi : L*W≤ i) (hw : 0<w)
    (hcover : (2*L+1)*W+2≤q*w) (x : ℕ)
    (hx : (i:ℝ)-L*W≤(x:ℝ)-v*t ∧ (x:ℝ)-v*t≤(i:ℝ)+((L:ℝ)+1)*W) :
    let a := lossAnchor i W L v t
    ∃ j : Fin q,a+j.val*w≤ x ∧ x< a+(j.val+1)*w := by
  let a := lossAnchor i W L v t
  obtain ⟨hlo,hhi⟩ := loss_anchor_covers i W L (q*w) t v hv hi hcover x hx
  let j := (x-a)/w
  have hj : j< q := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    omega
  have h1 : j*w≤ x-a := Nat.div_mul_le_self _ _
  have h2 := Nat.mod_lt (x-a) hw
  have h3 := Nat.mod_add_div' (x-a) w
  refine ⟨⟨j,hj⟩,?_⟩
  change a+j*w≤x ∧ x < a+(j+1)*w
  rw [Nat.add_mul]
  change (x-a)%w+j*w=x-a at h3
  omega

#print axioms choose_ancestor_bins
#print axioms ancestor_bin_at
end KpzJumpAudit.FiniteLPP
