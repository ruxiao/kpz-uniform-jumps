import JumpAncestorChosenBins
import JumpAncestorBins
import JumpAncestorWindowProb
import JumpAncestorStripMass
import JumpAncestorMeasurableActual

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Turn the exact simultaneous confinement event (17.1) into the
deterministic disjoint BKR witness inclusion. The only scale inputs
are actual proven width/amplitude ratios, and finite window padding. -/
theorem ancestor_good_bins {N n i : ℕ} (hn : 0<n) (hnN : n≤N)
    (μ : Measure ℝᵒᵈ) (b d K κ : ℝ) (hκ : 0<κ)
    (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (l L Q : ℕ)
    (hl : 2≤l) (hQ : 0<Q)
    (D E : ℝ) (hD : 0<D) (hE : 0<E) :
    let A := fun t=>timeScale t μ b d
    let W := fun t=>timeWidth t μ b d K
    let c := preferredPos n μ b d
    let v := (c:ℝ)/n
    ∀ (hpad : i+c+W n+n≤N)
    (hW : ∀ t,0<W t) (hkn : l^4≤n)
    (HR : ∀ h T : ℕ,0<h→h≤T→ (W T:ℝ)≤D*T/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (hgood : ancestorWindowBound hnN μ b d K κ l hpad ω Z)
    (hcount : l^10≤ancestorCount Z ω b d n (i+c) (W n))
    (hL : 2*(8+κ+2)/κ+1/2≤L)
    (hlarge : 2*E*(8+κ+1+(κ/4)*((L:ℝ)+1))≤l)
    (hi : (L*l)*W n ≤ i)
    (cover : ∀ w : ℕ,0<w → (W n:ℝ)≤2*D*(l:ℝ)^4*w → (2*(L*l)+1)*W n+2≤(Q*l^5)*w),
    let cut := balancedCut n (l^4)
    let w (j : ℕ) := W (cut (j+1)-cut j)
    let anchor (j : ℕ) := lossAnchor i (W n) (L*l) v (cut j)
    ω ∈ ⋃ u ∈ (Finset.univ : Finset (Fin (l^4) × Fin (Q*l^5))),
      disjointHighPaths (ancestorBinPred (cut u.1.val) (cut (u.1.val+1)-cut u.1.val)
        (anchor u.1.val+u.2.val*w u.1.val) (w u.1.val))
        b d (-A (cut (u.1.val+1)-cut u.1.val)) (l/Q) := by
  dsimp only
  intro hpad hW hkn HR hgood hcount hL hlarge hi cover
  let A := fun t=>timeScale t μ b d
  let W := fun t=>timeWidth t μ b d K
  let c := preferredPos n μ b d
  let v := (c:ℝ)/n
  let cut := balancedCut n (l^4)
  let w (j : ℕ) := W (cut (j+1)-cut j)
  let anchor (j : ℕ) := lossAnchor i (W n) (L*l) v (cut j)
  let C := 8+κ
  let R := 2*(C+2)*(l:ℝ)/κ+1/2
  let M := C+1+(κ/4)*((L:ℝ)+1)
  have hl' : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  have hl1 : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
  have hR : R≤(L:ℝ)*l := by
    unfold R C
    have H := mul_le_mul_of_nonneg_right hL hl'.le
    have he : (2*(8+κ+2)/κ+1/2)*l = 2*(8+κ+2)*l/κ+l/2 := by ring
    rw [he] at H
    linarith
  have hA (t : ℕ) : 0<A t := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one t μ b d)
  have hM : 0≤M := by unfold M C; positivity
  have hposW (t : ℕ) : 0≤(W t:ℝ) := by positivity
  have hsum := ancestor_strip_mass A (fun t=>(W t:ℝ)) D E M hD hE hM hA hposW HR n l (by omega) hkn hlarge
  have hv0 : 0≤v ∧ v≤1 := by
    have hc : c≤n := preferredPos_le n μ b d
    unfold v
    exact ⟨by positivity,(div_le_one (by exact_mod_cast hn : (0:ℝ)<n)).2 (by exact_mod_cast hc)⟩
  have hvn : v*n=c := by unfold v;field_simp
  have hc0 : cut 0=0 := balancedCut_zero _ _
  have hcN : cut (l^4)=n := balancedCut_last _ _ (Nat.pow_pos (by omega))
  have hm : Monotone cut := balancedCut_mono _ _
  change i+c+W n+n≤N at hpad
  apply ancestor_count_implies_bins Z ω b d n (i+c) (W n) l Q hnN hpad (by omega) hQ
    cut hc0 hcN hm w anchor A hcount
  · intro j hj
    have hjAlias : j≤timeWidth n μ b d K := hj
    have H := (hgood (i+c+j) (by unfold c;omega) (by unfold c;change i+preferredPos n μ b d+j ≤ i+preferredPos n μ b d+timeWidth n μ b d K;omega)).2
    change |prefixScore (Seg.env (winnerSegment Z ω b d n (i+c+j) hnN (by omega)) ω) b d
      (winnerPath Z ω b d n (i+c+j) hnN (by omega)) n|/A n≤C*l+l+(κ/4)*(R+1) at H
    have hM' : C*l+l+(κ/4)*(R+1)≤M*l := by
      have H' := mul_le_mul_of_nonneg_left (show R+1≤((L:ℝ)+1)*l by linarith only [hR,hl1]) (by positivity : 0≤κ/4)
      unfold M
      nlinarith only [H']
    have hAbs := (div_le_iff₀ (hA n)).1 (H.trans hM')
    have hlow := (abs_le.mp hAbs).1
    exact (neg_le_neg hsum).trans (by simpa [mul_assoc] using hlow)
  · intro j hj k hk
    have ht : cut k≤n := by rw [←hcN];exact hm hk.le
    let x := winningPosition (winnerParent Z ω b d) n (i+c+j) (cut k)
    have hjAlias : j≤timeWidth n μ b d K := hj
    have H := (hgood (i+c+j) (by unfold c;omega) (by unfold c;change i+preferredPos n μ b d+j ≤ i+preferredPos n μ b d+timeWidth n μ b d K;omega)).1 (cut k) n ht le_rfl
    rw [winnerMoving_eq _ _ _ _ _ _ _ _ _ _ ht,winnerMoving_eq _ _ _ _ _ _ _ _ _ _ le_rfl,
      winningPosition_end] at H
    rw [hvn] at H
    have H' := abs_le.mp (H.trans (mul_le_mul_of_nonneg_right hR (by positivity : 0≤(W n:ℝ))))
    have hj' : (j:ℝ)≤W n := by exact_mod_cast hj
    have hj0 : 0≤(j:ℝ) := by positivity
    push_cast at H'
    have hx : (i:ℝ)-(L*l:ℕ)*W n≤(x:ℝ)-v*cut k ∧
        (x:ℝ)-v*cut k≤(i:ℝ)+(((L*l:ℕ):ℝ)+1)*W n := by
      change _≤(x:ℝ)-v*cut k-((i:ℝ)+c+j-c) ∧ _ at H'
      push_cast
      constructor <;> linarith only [H'.1,H'.2,hj',hj0]
    have hratio := (ancestor_slice_scales A (fun t=>(W t:ℝ)) D E hD hE hA hposW HR n l k (by omega) hkn hk).2
    exact ancestor_bin_at i (W n) (L*l) (w k) (Q*l^5) (cut k) v hv0 hi (hW _) (cover _ (hW _) hratio) x hx

#print axioms ancestor_good_bins
end KpzJumpAudit.FiniteLPP
