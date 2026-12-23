import JumpFullLossConstants

noncomputable section
open Classical Set
namespace KpzJumpAudit.FiniteLPP

def lossAnchor (x W L : ℕ) (v : ℝ) (t : ℕ) : ℕ :=
  x-L*W+⌊v*t⌋₊

theorem loss_anchor_covers (x W L w t : ℕ) (v : ℝ) (hv : 0≤v ∧ v≤1)
    (hx : L*W≤x) (hw : (2*L+1)*W+2≤w) (p : ℕ)
    (h : (x:ℝ)-L*W≤(p:ℝ)-v*t ∧
      (p:ℝ)-v*t≤(x:ℝ)+((L:ℝ)+1)*W) :
    lossAnchor x W L v t≤p ∧ p<lossAnchor x W L v t+w := by
  let e := ⌊v*t⌋₊
  have he : (e:ℝ)≤v*t := Nat.floor_le (mul_nonneg hv.1 (Nat.cast_nonneg _))
  have he' : v*t<(e:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : (((lossAnchor x W L v t):ℕ):ℝ)=(x:ℝ)-L*W+e := by
    unfold lossAnchor e
    push_cast [Nat.cast_sub hx]
    ring
  have hw' : (2*(L:ℝ)+1)*W+2≤w := by exact_mod_cast hw
  constructor
  · exact_mod_cast (show (lossAnchor x W L v t:ℝ)≤p by rw [hh];linarith only [h.1,he])
  · exact_mod_cast (show (p:ℝ)<(lossAnchor x W L v t:ℝ)+w by rw [hh];linarith only [h.2,he',hw'])

theorem loss_anchor_margin (x W L t : ℕ) (v : ℝ) (hv : 0≤v ∧ v≤1) :
    x-L*W≤lossAnchor x W L v t ∧ lossAnchor x W L v t≤x+t := by
  unfold lossAnchor
  have he : ⌊v*t⌋₊≤t := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (mul_nonneg hv.1 (Nat.cast_nonneg _))).mpr
    push_cast
    have h := mul_le_mul_of_nonneg_right hv.2 (show (0:ℝ)≤t by positivity)
    linarith
  omega

theorem choose_loss_window_count (D : ℝ) (hD : 0<D) (L k : ℕ) :
    ∃ q : ℕ,0<q ∧ ∀ W w : ℕ,0<w → (W:ℝ)≤2*D*k*w →
      (2*L+1)*W+2≤q*w := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*(L:ℝ)+1)*2*D*k+2)
  have hq' : 0<q := by
    exact_mod_cast ((show (0:ℝ)≤(2*(L:ℝ)+1)*2*D*k+2 by positivity).trans_lt hq)
  refine ⟨q,hq',?_⟩
  intro W w hw hW
  have hw' : (1:ℝ)≤w := by exact_mod_cast hw
  have hm := mul_le_mul_of_nonneg_left hW (show 0≤2*(L:ℝ)+1 by positivity)
  have h := mul_le_mul_of_nonneg_right hq.le (show (0:ℝ)≤w by positivity)
  exact_mod_cast (show (2*(L:ℝ)+1)*W+2≤(q:ℝ)*w from by nlinarith only [hm,h,hw'])

#print axioms loss_anchor_covers
#print axioms loss_anchor_margin
#print axioms choose_loss_window_count
end KpzJumpAudit.FiniteLPP
