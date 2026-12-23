import JumpAncestorGoodBins
import JumpAncestorProductTail
import JumpAncestorBinLoss
import JumpAncestorPaddingChoice
import JumpAncestorCountLaw
import JumpAncestorInputMoments
import JumpAncestorLowerUniform
import JumpCompactAncestorConfinement
import JumpAncestorBinLossCompact

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Exact fixed-Uniform ancestor-count tail from the simultaneous
window confinement and full-duration loss events at the same r.
The width is the actual mean-deficit width, not n^(2/3) assumed. -/
theorem uniform_ancestor_count_tail_compact (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
    (HS : ∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r)
    (C₁ C₂ C₃ Ls U : ℝ) (hC₁:0<C₁) (hC₂:0<C₂) (hC₃:0<C₃) (hLs:0<Ls) (hU:0<U)
    (Hscale : ∀ d∈Icc a e,∀ T : ℕ,0<T →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 ∧
        Ls*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T))
    (Hloss : ∀ B : ℝ,1≤B → ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧ ∀ d∈Icc a e,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,T₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ,∀ N i : ℕ,M≤ i→i+W+M≤N →
          p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ)
    (B : ℝ) (hB : 0<B) :
    ∃ L₀ Q : ℕ,0<Q ∧ 2*Q≤L₀ ∧
      ∃ γ C δ : ℝ,0<γ ∧ 0<C ∧ 0<δ ∧ δ<1 ∧
      ∀ d∈Icc a e,∀ (ρ : Measure AncInput) [IsProbabilityMeasure ρ],
      (∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) →
      (∀ r : ℝ,1≤r→∀ k : ℕ,0<k→
        eLpNorm (fun s : AncInput=>s k) (ENNReal.ofReal r) ρ≤ENNReal.ofReal (B*r*√(k:ℝ))) →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
      ∀ n l : ℕ,0<n→L₀≤l→
        let W := timeWidth n (μ:Measure ℝᵒᵈ) b d K
        P.real {s | l^10 ≤ integerAncestorCount b d n 0 W s}≤
          C*exp (-γ*√(l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q) := by
  let μ := LPP.uniformWeights
  obtain ⟨γ,C,hγ,hC,Hconf⟩ := uniform_ancestor_confinement_compact (Ω:=AncInput) a e hae r hr HS C₃ hC₃
    (fun d hd T hT=>(Hscale d hd T hT).2.2.1) B hB
  obtain ⟨D,E,hD,hE,HR⟩ := uniform_scale_time_ratio_compact (Icc a e) r C₁ C₂ C₃ Ls U hC₁ hC₂ hC₃ hLs hU Hscale
  obtain ⟨T₀,p,hp,hp1,HP⟩ := uniform_ancestor_bin_loss_compact a e r Hloss
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ;positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (2*(8+κ+2)/κ+1/2)
  obtain ⟨Q,hQ,HQ⟩ := choose_ancestor_bins D hD L
  obtain ⟨L₁,hL₁⟩ := exists_nat_gt (2*E*(8+κ+1+(κ/4)*((L:ℝ)+1)))
  let L₀ := L₁+T₀+2*Q+2
  let δ := 1-p
  have hδ : 0<δ := by unfold δ;linarith
  have hδ1 : δ<1 := by unfold δ;linarith
  refine ⟨L₀,Q,hQ,by unfold L₀;omega,γ,C,δ,hγ,hC,hδ,hδ1,?_⟩
  intro d hd' ρ hρprob hρ hX
  let b := intercept (simplex μ) d
  let X := fun (i : ℤ) (s : AncInput)=>s i
  obtain ⟨ν,hν,HG⟩ := Hconf d hd' ρ X (stationary_input_all_increments ρ hρ B hX)
  dsimp only
  intro n l hn hl
  let W := timeWidth n (μ:Measure ℝᵒᵈ) b d K
  let A := fun t=>timeScale t (μ:Measure ℝᵒᵈ) b d
  let V := fun t=>timeWidth t (μ:Measure ℝᵒᵈ) b d K
  let c := preferredPos n (μ:Measure ℝᵒᵈ) b d
  let u := (c:ℝ)/n
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  have hμ : ∀ᵐ w ∂(μ:Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←LPP.uniform_conditionB.support];exact Measure.support_mem_ae
  letI hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hV (t : ℕ) : 0<V t := @timeWidth_pos t (μ:Measure ℝᵒᵈ) hd hμ b d K hK
  have hl2 : 2≤l := by unfold L₀ at hl;omega
  have hW : W≤n+1 := by
    unfold W timeWidth timeBand
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  by_cases hbig : l^10≤W+1
  · have h4 : l^4≤n := by
      have h6 : 2≤l^6 := by have := Nat.pow_le_pow_left hl2 6;omega
      have h10 : 2*l^4≤l^10 := by
        rw [show l^10=l^6*l^4 by rw [←pow_add]]
        exact Nat.mul_le_mul_right _ h6
      have hp4 : 2≤l^4 := by have := Nat.pow_le_pow_left hl2 4;omega
      omega
    let cut := balancedCut n (l^4)
    let m (j : Fin (l^4)) := cut (j.val+1)-cut j.val
    let w (j : Fin (l^4)) := V (m j)
    have hm (j : Fin (l^4)) : T₀≤m j := by
      have H := ancestor_strip_length_lower n W l hl2 hW hbig j.val
      have H' : l≤l^6 := by simpa using Nat.pow_le_pow_right (by omega : 0<l) (by omega : 1≤6)
      unfold L₀ at hl
      exact (show T₀≤l^6-1 by omega).trans H
    choose M HM using fun j : Fin (l^4)=>HP d hd' (m j) (hm j)
    have hc : c≤n := preferredPos_le n _ b d
    have hu : 0≤u ∧ u≤1 := by
      unfold u
      exact ⟨by positivity,(div_le_one (by exact_mod_cast hn : (0:ℝ)<n)).2 (by exact_mod_cast hc)⟩
    have hcut (j : Fin (l^4)) : cut j.val≤n := by
      have H := balancedCut_mono n (l^4) j.isLt.le
      rw [balancedCut_last n (l^4) (Nat.pow_pos (by omega))] at H
      exact H
    obtain ⟨i,N,hi,hmargin,hnN,hpad,hpad',hbin⟩ := ancestor_padding_choice n c W r L l Q hc hn u hu
      (fun j=>cut j.val) m w M hcut
    let bins : Finset (Fin (l^4)×Fin (Q*l^5)) := Finset.univ
    let anchor (j : Fin (l^4)) := lossAnchor i W (L*l) u (cut j.val)
    let pred (j : Fin (l^4)×Fin (Q*l^5)) : Segment N→Prop :=
      ancestorBinPred (cut j.1.val) (m j.1) (anchor j.1+j.2.val*w j.1) (w j.1)
    let H (j : Fin (l^4)×Fin (Q*l^5)) := -A (m j.1)
    let bad : Set (State×AncInput) := {s | ¬ancestorWindowBound hnN (μ:Measure ℝᵒᵈ) b d K κ l hpad
      (fromStationary N s.1) (fun y=>s.2 y-s.2 i)}
    let many : Set (State×AncInput) := {s | l^10≤ancestorCount (fun y=>s.2 y-s.2 i) (fromStationary N s.1) b d n (i+c) W}
    have hbad : ((ν:Measure State).prod ρ).real bad≤C*exp (-γ*√(l:ℝ)) :=
      HG N n i hn hnN hpad hi hpad' l (by exact_mod_cast (show 1≤l by omega))
    have hprob (j : Fin (l^4)×Fin (Q*l^5)) (hj : j∈bins) :
        (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real (segEvent N (pred j) b d (H j))≤δ := by
      obtain ⟨h1,h2,h3⟩ := hbin j.1 j.2
      exact HM j.1 N (cut j.1.val) (anchor j.1+j.2.val*w j.1) h1 h2 h3
    have hinc : many⊆bad∪{s | fromStationary N s.1∈⋃ j∈bins,disjointHighPaths (pred j) b d (H j) (l/Q)} := by
      intro s hmany
      by_cases hb : s∈bad
      · exact Or.inl hb
      · right
        have hgood : ancestorWindowBound hnN (μ:Measure ℝᵒᵈ) b d K κ l hpad
            (fromStationary N s.1) (fun y=>s.2 y-s.2 i) := not_not.mp hb
        have hlarge : 2*E*(8+κ+1+(κ/4)*((L:ℝ)+1))≤l :=
          hL₁.le.trans (by exact_mod_cast (show L₁≤l by unfold L₀ at hl;omega))
        exact ancestor_good_bins hn hnN (μ:Measure ℝᵒᵈ) b d K κ hκ (fun y=>s.2 y-s.2 i)
          (fromStationary N s.1) l L Q hl2 hQ D E hD hE hpad hV h4 (HR d hd') hgood hmany hL.le hlarge hmargin
          (fun ww hww hh=>HQ l W ww (by omega) hww hh)
    have htail := ancestor_product_tail μ hν ρ bins pred b d H δ (C*exp (-γ*√(l:ℝ))) hδ.le (l/Q) bad many hbad hprob hinc
    have hcountLaw := ancestorCount_recovering_law N n (i+c) W i (l^10) b d μ ρ ν hν hρ (by omega) (by omega)
    change ((ν:Measure State).prod ρ).real many=P.real {s | l^10 ≤ integerAncestorCount b d n 0 W s} at hcountLaw
    rw [hcountLaw] at htail
    have hcard : (bins.card:ℝ)=(Q:ℝ)*(l:ℝ)^9 := by
      simp [bins,Fintype.card_prod]
      push_cast
      ring
    rw [hcard] at htail
    exact htail
  · have he : {s : AncState | l^10 ≤ integerAncestorCount b d n 0 W s}=∅ := by
      ext s
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      intro H
      have hcard := Finset.card_image_le (s:=Finset.range (W+1)) (f:=fun j=>stateAncestor b d n s (0+j))
      rw [Finset.card_range] at hcard
      exact hbig (H.trans hcard)
    change P.real {s | l^10 ≤ integerAncestorCount b d n 0 W s}≤_
    rw [he,measureReal_empty]
    positivity

#print axioms uniform_ancestor_count_tail_compact
end KpzJumpAudit.FiniteLPP
