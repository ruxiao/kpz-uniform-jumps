import JumpSharedStrip
import JumpFullLossConstants
import JumpLossWindowCover
import JumpTimeShiftLoss
import JumpHighFullPathWindows
import JumpPreferredGoodProbability
import JumpDisjointTimeWindows
import JumpMiddleLongWindow

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Uniform one-block width expansion, using the actual finite iid
high-path event and disjoint time-window certificates. All constants
are fixed before the slope and h. -/
theorem uniform_width_expansion (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
    (hs : ∀ d∈Icc a e, SharedStripBound LPP.uniformWeights d r)
    (C₂ C₃ : ℝ) (hC₂ : 0<C₂) (hC₃ : 0<C₃)
    (Hscale : ∀ d∈Icc a e,∀ T : ℕ,0<T →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      A^2≤C₂*W ∧ W≤C₃*A^2)
    (Hloss : ∀ B : ℝ,1≤B → ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧ ∀ d∈Icc a e,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,T₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ,∀ N i : ℕ,M≤ i→i+W+M≤N →
          p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ) :
    ∃ n H : ℕ,1<n ∧ 0<H ∧ ∀ d∈Icc a e,∀ h : ℕ,H≤h →
      let b := intercept (simplex LPP.uniformWeights) d
      let W := fun t=>timeWidth t (LPP.uniformWeights:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
      2*W h<W (n*h) := by
  let μ := LPP.uniformWeights
  let ν : Measure ℝᵒᵈ := μ
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure μ)
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ;positivity
  have hrate : 0<rate := by unfold rate;positivity
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hμ : ∀ᵐ w ∂ν,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [← LPP.uniform_conditionB.support];exact Measure.support_mem_ae
  obtain ⟨L,z,hz,hL,hunion⟩ := choose_loss_corridor κ rate 4 hκ hrate (by norm_num)
  let q := 4*L+4
  have hq : 0<q := by unfold q;omega
  let B := max 1 ((4+2*z)*Real.sqrt (2*C₂*C₃))
  have hB : 1≤B := le_max_left _ _
  obtain ⟨H₀,p,hp,HL⟩ := Hloss B hB
  let p₀ := min p (1/2)
  let δ := 1-p₀^q
  have hp₀ : 0<p₀ := lt_min hp (by norm_num)
  have hp₀' : p₀≤1/2 := min_le_right _ _
  have hδ0 : 0≤δ := by
    unfold δ
    have H := pow_le_pow_left₀ hp₀.le (show p₀≤1 by linarith) q
    simpa using H
  have hδ1 : δ<1 := by
    unfold δ
    have H : 0<p₀^q := by positivity
    linarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/4) hδ1
  let k := n+2
  have hk : 1<k := by unfold k;omega
  have hδk : δ^k<1/4 := by
    unfold k
    rw [pow_add]
    have h2 : δ^2≤1 := by nlinarith only [hδ0,hδ1,mul_nonneg hδ0 (sub_nonneg.mpr hδ1.le)]
    calc
      δ^n*δ^2≤δ^n*1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ0 _)
      _<1/4 := by simpa using hn
  refine ⟨k,H₀+1,hk,by omega,?_⟩
  intro d hd h hh
  let b := intercept (simplex μ) d
  let A := fun t=>timeScale t ν b d
  let W := fun t=>timeWidth t ν b d K
  let T := k*h
  let V := (preferredPos T ν b d:ℝ)/T
  have hhpos : 0<h := by omega
  have hTpos : 0<T := Nat.mul_pos (by omega) hhpos
  have hW (t : ℕ) : 0<W t := timeWidth_pos t ν hμ b d K hK
  have hA (t : ℕ) : 0<A t := zero_lt_one.trans_le (timeScale_ge_one t ν b d)
  have hV : 0≤V ∧ V≤1 := by
    refine ⟨by unfold V;positivity,?_⟩
    apply (div_le_iff₀ (by exact_mod_cast hTpos : (0:ℝ)<T)).2
    rw [one_mul];exact_mod_cast preferredPos_le T ν b d
  change 2*W h<W T
  by_contra! hc
  have hc' : (W T:ℝ)≤2*W h := by exact_mod_cast hc
  have hcompare : A T≤Real.sqrt (2*C₂*C₃)*A h := by
    have H₁ := (Hscale d hd T hTpos).1
    have H₂ := (Hscale d hd h hhpos).2
    change (A T)^2≤C₂*(W T:ℝ) at H₁
    change (W h:ℝ)≤C₃*(A h)^2 at H₂
    have H₃ := mul_le_mul_of_nonneg_left (hc'.trans (mul_le_mul_of_nonneg_left H₂ (by norm_num))) hC₂.le
    have H₄ := Real.sq_sqrt (by positivity : 0≤2*C₂*C₃)
    by_contra! H
    have Hsq := pow_lt_pow_left₀ H (mul_nonneg (Real.sqrt_nonneg _) (hA h).le) (by norm_num : (2:ℕ)≠0)
    rw [show (Real.sqrt (2*C₂*C₃)*A h)^2=(Real.sqrt (2*C₂*C₃))^2*(A h)^2 by ring,H₄] at Hsq
    nlinarith only [H₁,H₃,Hsq]
  have hLoss : (4+2*z)*A T≤B*A h :=
    (mul_le_mul_of_nonneg_left hcompare (by linarith)).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hA h).le)
  have hcover : (2*L+1)*W T+2≤q*W h := by
    have H := Nat.mul_le_mul_left (2*L+1) hc
    have h1 := hW h
    calc
      (2*L+1)*W T+2≤(2*L+1)*(2*W h)+2 := Nat.add_le_add_right H 2
      _=(4*L+2)*W h+2 := by ring
      _≤q*W h := by
        unfold q
        rw [show (4*L+4)*W h=(4*L+2)*W h+2*W h by ring]
        omega
  obtain ⟨M,HM⟩ := HL d hd h (by omega)
  let x := (16*r^2+3+L)*W T+5*T+M+q*W h+h+1
  let N := x+W T+x
  let P := Measure.infinitePi (fun _ : Site N=>ν)
  let anchor := fun j=>lossAnchor x (W T) L V (j*h)
  have hMrg : (16*(r:ℝ)^2+3+L)*(W T:ℝ)+5*T≤x := by
    unfold x; push_cast
    nlinarith only [show 0≤(M:ℝ)+q*W h+h+1 by positivity]
  have hxN : (x:ℝ)+W T+x≤N := by exact_mod_cast (le_rfl : x+W T+x≤N)
  obtain ⟨_,_,_,hstart,_⟩ := hs d hd
  have hG : (1/2:ℝ)≤P.real (goodStripFamily N T ν b d K κ z x (W T) L) := by
    have HH := goodStripFamily_probability N T ν b d K κ z x (300*Real.exp (-rate*z)) (W T) L
      (fun j hj=>by
        have hj' : (j:ℝ)≤2*L := by exact_mod_cast (show j≤2*L by omega)
        have hj0 : (0:ℝ)≤j := by positivity
        apply hstart N T hTpos (x+((j:ℝ)-L)*W T) z hz
        · change 8*(r:ℝ)^2*W T+2*W T+2*T≤x+((j:ℝ)-L)*W T
          nlinarith only [hMrg,mul_nonneg hj0 (show (0:ℝ)≤W T by positivity),
            show 0≤8*(r:ℝ)^2*W T by positivity,show (0:ℝ)≤W T by positivity,show (0:ℝ)≤T by positivity]
        · change (x:ℝ)+((j:ℝ)-L)*W T+W T≤(N:ℝ)-3*T-16*(r:ℝ)^2*W T
          have Hj := mul_le_mul_of_nonneg_right hj' (show (0:ℝ)≤W T by positivity)
          nlinarith only [hxN,hMrg,Hj,show (0:ℝ)≤W T by positivity,show (0:ℝ)≤T by positivity])
    exact (show (1/2:ℝ)≤1-(2*(L:ℝ)+1)*(300*Real.exp (-rate*z)) by linarith only [hunion]).trans HH
  have hxL : L*W T+M≤x := by
    unfold x
    have := Nat.mul_le_mul_right (W T) (show L≤16*r^2+3+L by omega)
    omega
  have hprob (j : ℕ) (hj : j<k) :
      p₀^q≤P.real (segEvent N (middleWindowPred (j*h) h (anchor j) (q*W h) false) b d (-B*A h))ᶜ := by
    apply middle_long_window_loss N (j*h) h (anchor j) (W h) q false ν b d (-B*A h) p₀ hp₀.le (hW h)
    intro u
    let y := anchor j+u.val*W h
    let N' := y+W h+M+h
    have hst : j*h≤T := Nat.mul_le_mul_right h hj.le
    have ha := loss_anchor_margin x (W T) L (j*h) V hV
    change x-L*W T≤anchor j ∧ anchor j≤x+j*h at ha
    have hy : M≤y := by unfold y;omega
    have hy' : y+W h≤x+T+q*W h := by
      have H := Nat.mul_le_mul_right (W h) (Nat.succ_le_of_lt u.isLt)
      rw [Nat.succ_eq_add_one,Nat.add_mul,one_mul] at H
      unfold y;omega
    have hsp : j*h+N'≤N := by
      unfold N' N
      have hxlarge : 2*T+q*W h+M+h≤x := by unfold x;omega
      omega
    have hpad : y+W h+M≤N' := by unfold N';omega
    have hp0 := HM N' y hy hpad
    have hp1 := shift_start_window_loss ν N' N 0 h y (W h) (j*h) 0 hsp (by omega)
      (by unfold N';omega) (by unfold N';omega) b d (-B*A h) p hp0
    exact (min_le_left _ _).trans (by simpa only [zero_add,Nat.add_zero,y] using hp1)
  have hevent (j : ℕ) (hj : j<k) :
      P.real (segEvent N (middleWindowPred (j*h) h (anchor j) (q*W h) false) b d (-B*A h))≤δ := by
    have H := hprob j hj
    rw [measureReal_compl (segEvent_measurable _ _ _ _ _),probReal_univ] at H
    unfold δ;linarith
  let full := Seg.make N 0 x T (preferredPos T ν b d) (by
    unfold N x;omega) (by unfold N x;omega) (preferredPos_le T ν b d)
  have hJ := preferred_good_intersection ν hμ b d K κ z x full rfl rfl hG
  have Hinc : goodStripFamily N T ν b d K κ z x (W T) L ∩
      {ω | -4*A T≤Seg.score full ω b d} ⊆
      {ω | ∀ j<k,ω∈segEvent N (middleWindowPred (j*h) h (anchor j) (q*W h) false) b d (-B*A h)} := by
    rintro ω ⟨hg,hf⟩
    have hc₀ (j : ℕ) (hj : j<k) (y : ℕ)
        (hy : (x:ℝ)-L*W T≤(y:ℝ)-V*(j*h) ∧ (y:ℝ)-V*(j*h)≤x+((L:ℝ)+1)*W T) :
        anchor j≤y ∧ y < anchor j+q*W h :=
      loss_anchor_covers x (W T) L (q*W h) (j*h) V hV (by omega) hcover y (by simpa only [Nat.cast_mul] using hy)
    have hstart₀ : (x:ℝ)≤Seg.startPos full ∧ (Seg.startPos full:ℝ)≤x+W T := by
      change (x:ℝ)≤x ∧ (x:ℝ)≤x+W T
      exact ⟨le_rfl,by linarith [show 0≤(W T:ℝ) by positivity]⟩
    have H := high_full_path_all_windows ν b d K κ z x 4 (B*A h) anchor (q*W h) hκ (hW T) hL (by rfl : k*h≤T) hLoss hc₀ ω hg full rfl rfl hstart₀ hf
    simpa only [Set.mem_setOf_eq,neg_mul] using H
  have hupper := consecutive_window_high_probability ν 0 h k (fun j=>middleWindowPred (j*h) h (anchor j) (q*W h) false) b d (-B*A h) δ (fun j a ha=>⟨by simpa only [zero_add] using ha.1,ha.2.1⟩) hδ0
    (fun j hj=>by simpa only [zero_add] using hevent j hj)
  have hbad := hJ.trans ((measureReal_mono (μ:=P) Hinc).trans (by simpa only [zero_add] using hupper))
  linarith only [hbad,hδk]

#print axioms uniform_width_expansion
end KpzJumpAudit.FiniteLPP
