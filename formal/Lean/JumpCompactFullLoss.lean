import JumpFullLossDet
import JumpTimeShiftLoss
import JumpUniformScaleTimeShared
import JumpCompactP2All
import JumpLossWindowCover

set_option maxHeartbeats 1200000

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Actual fixed-law Uniform full-duration common loss, §16.3 start
orientation, in the padded finite model. A fixed number of smaller
loss windows is imposed on the SAME iid environment using Harris.
Every path, with any free terminal, is controlled. -/
theorem uniform_full_time_loss_compact (S : Set ℝ) (r : ℕ) (hr : 10≤r)
    (hs : ∀ d∈S,SharedStripBound LPP.uniformWeights d r)
    (D E : ℝ) (hD : 0<D) (hE : 0<E)
    (HR : ∀ d∈S,let b := intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      ∀ h T : ℕ,0<h → h≤T →
        let A := fun n=>timeScale n (LPP.uniformWeights:Measure ℝᵒᵈ) b d
        let W := fun n=>(timeWidth n (LPP.uniformWeights:Measure ℝᵒᵈ) b d K:ℝ)
        W T ≤ D*(T:ℝ)/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h)
    (H₀ : ℕ) (α : ℝ) (hα : 0<α)
    (HP : ∀ d∈S,let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,H₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ u m B : ℕ,0<u ∧ 0<m ∧ u+m+u≤T ∧
          ∀ (k N i : ℕ), B ≤ i → i+k*W+B ≤ N → ∀ terminal : Bool,
          α^k ≤ (Measure.infinitePi (fun _ : Site N => (μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred u m i (k*W) terminal) b d (-A/8))ᶜ) :
    ∀ B : ℝ,1≤B → ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧ ∀ d∈S,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,T₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ, ∀ N i : ℕ, M≤ i → i+W+M≤N →
          p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ := by
  let μ := LPP.uniformWeights
  let ν : Measure ℝᵒᵈ := μ
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure μ)
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ;positivity
  have hrate : 0<rate := by unfold rate;positivity
  have hμ : ∀ᵐ w ∂ν,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [← LPP.uniform_conditionB.support];exact Measure.support_mem_ae
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  intro B hB
  obtain ⟨L,z,hz,hL,hunion⟩ := choose_loss_corridor κ rate B hκ hrate hB
  obtain ⟨k,hk,HC⟩ := choose_loss_count D E B z hD hE hB hz
  obtain ⟨q,hq,HQ⟩ := choose_loss_window_count D hD L k
  let T₀ := k*(H₀+1)
  let p := (1/2:ℝ)*(α^q)^k
  refine ⟨T₀,p,by unfold p;positivity,?_⟩
  intro d hdS
  let b := intercept (simplex μ) d
  obtain ⟨_,_,_,hstart,_⟩ := hs d hdS
  specialize HR d hdS
  specialize HP d hdS
  try dsimp only
  intro T hT
  let h := T/k
  let A := timeScale T ν b d
  let a := timeScale h ν b d
  let W := timeWidth T ν b d K
  let w := timeWidth h ν b d K
  let V := (preferredPos T ν b d:ℝ)/T
  have hkT : k≤T := by unfold T₀ at hT;have := Nat.mul_le_mul_left k (show 1≤H₀+1 by omega);simp at this;omega
  obtain ⟨hh,hhT,hkh,_,Hcount⟩ := HC T hkT
  have hTpos : 0<T := hk.trans_le hkT
  have hvV : 0≤V ∧ V≤1 := by
    refine ⟨by unfold V;positivity,?_⟩
    apply (div_le_iff₀ (by exact_mod_cast hTpos : (0:ℝ)<T)).mpr
    rw [one_mul];exact_mod_cast preferredPos_le T ν b d
  have hw : 0<w := timeWidth_pos h ν hμ b d K hK
  have hW : 0<W := timeWidth_pos T ν hμ b d K hK
  have ha : 0<a := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one h ν b d)
  have hw' : 0<(w:ℝ) := by exact_mod_cast hw
  obtain ⟨hwRat,haRat⟩ := HR h T hh hhT
  obtain ⟨habsorb,hcoverw⟩ := Hcount A a w W ha hw' haRat hwRat
  have hcover : (2*L+1)*W+2≤q*w := HQ W w hw hcoverw
  have hh0 : H₀≤h := by
    apply (Nat.le_div_iff_mul_le hk).2
    unfold T₀ at hT
    have H := Nat.mul_le_mul_left k (show H₀≤H₀+1 by omega)
    simpa [Nat.mul_comm] using H.trans hT
  obtain ⟨u,m,M₀,hu,hm,hum,HP₀⟩ := HP h hh0
  have htimes : u+k*m≤T := by
    have hm' : m≤h := by omega
    have hm'' : u+m≤h := by omega
    have H := Nat.mul_le_mul_left k hm''
    have Hu : u≤k*u := by simpa using Nat.mul_le_mul_right u (show 1≤k by omega)
    rw [Nat.mul_add] at H
    change k*h≤T at hkh
    omega
  let M := (16*r^2+3+L)*W+5*T+M₀+q*w+h+1
  refine ⟨M,?_⟩
  intro N i hi hN
  let P := Measure.infinitePi (fun _ : Site N=>ν)
  let anchor := fun j : Fin k=>lossAnchor i W L V (u+j.val*m)
  let Evt := fun j : Fin k=>middleWindowPred (N:=N) (u+j.val*m) m (anchor j) (q*w) false
  have hi' : (M:ℝ)≤ i := by exact_mod_cast hi
  change i+W+M≤N at hN
  have hN' : (i:ℝ)+W+M≤N := by exact_mod_cast hN
  have hMr : (M:ℝ)=(16*(r:ℝ)^2+3+L)*W+5*T+M₀+q*w+h+1 := by unfold M;push_cast;ring
  have hmarg : (16*(r:ℝ)^2+3+L)*W+5*T≤M := by
    rw [hMr]
    have hpos : 0≤(M₀:ℝ)+q*w+h+1 := by positivity
    linarith
  have hG : (1/2:ℝ)≤P.real (goodStripFamily N T ν b d K κ z i W L) := by
    have HH := goodStripFamily_probability N T ν b d K κ z i (300*Real.exp (-rate*z)) W L
      (fun j hj=>by
        have hj' : (j:ℝ)≤2*L := by exact_mod_cast (show j≤2*L by omega)
        have hj0 : (0:ℝ)≤j := by positivity
        apply hstart N T hTpos (i+((j:ℝ)-L)*W) z hz
        · change 8*(r:ℝ)^2*W+2*W+2*T≤ i+((j:ℝ)-L)*W
          nlinarith only [hi',hmarg,mul_nonneg hj0 (show (0:ℝ)≤W by positivity),
            show 0≤8*(r:ℝ)^2*W by positivity,show (0:ℝ)≤W by positivity,show (0:ℝ)≤T by positivity]
        · change (i:ℝ)+((j:ℝ)-L)*W+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W
          have Hj := mul_le_mul_of_nonneg_right hj' (show (0:ℝ)≤W by positivity)
          nlinarith only [hN',hmarg,Hj,show (0:ℝ)≤W by positivity,show (0:ℝ)≤T by positivity])
    exact (show (1/2:ℝ)≤1-(2*(L:ℝ)+1)*(300*Real.exp (-rate*z)) by linarith only [hunion]).trans HH
  have hiL : L*W+M₀≤ i := by
    have hLW := Nat.mul_le_mul_right W (show L≤16*r^2+3+L by omega)
    unfold M at hi
    omega
  have hLoss (j : Fin k) : α^q≤P.real (segEvent N (Evt j) b d (-a/8))ᶜ := by
    let s := j.val*m
    let x := anchor j
    let N' := x+q*w+M₀+h
    have hst : u+s≤T := by
      have Hj := Nat.mul_le_mul_right m (Nat.le_of_lt j.isLt)
      unfold s
      omega
    have ha := loss_anchor_margin i W L (u+s) V hvV
    change i-L*W≤ x ∧ x≤ i+(u+s) at ha
    have hxx : M₀≤ x := by omega
    have hN' : x+q*w+M₀≤N' := by unfold N';omega
    have hsp : s+N'≤N := by
      have hMlow : 2*T+q*w+M₀+h≤M := by unfold M;omega
      unfold N'
      omega
    have hxm : x+q*w+m≤N' := by unfold N';omega
    have hum' : u+m≤N' := by unfold N';omega
    have hp0 := HP₀ q N' x hxx hN' false
    have H := shift_start_window_loss ν N' N u m x (q*w) s 0 hsp (by omega) hxm hum' b d (-a/8) (α^q) hp0
    simpa only [Evt,anchor,s,x,Nat.add_comm s u,zero_add] using H
  have hJ := strip_family_and_losses ν b d K κ z i W L k Evt (-a/8) (1/2) (α^q)
    (by norm_num) (pow_nonneg hα.le _) hG hLoss
  have hsub : goodStripFamily N T ν b d K κ z i W L ∩ ⋂ j : Fin k,(segEvent N (Evt j) b d (-a/8))ᶜ ⊆
      (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ := by
    rintro ω ⟨hg,hl⟩ ⟨seg,hseg,hhS⟩
    have hc (j : Fin k) (x : ℕ) : (i:ℝ)-L*W≤(x:ℝ)-V*(u+j.val*m) ∧
        (x:ℝ)-V*(u+j.val*m)≤(i:ℝ)+((L:ℝ)+1)*W → anchor j≤ x ∧ x<anchor j+q*w := by
      simpa only [Nat.cast_add,Nat.cast_mul,anchor] using loss_anchor_covers i W L (q*w) (u+j.val*m) V hvV (by omega) hcover x
    have hAbs : -(k:ℝ)*(a/8)+2*z*A < -B*A := by linarith only [habsorb]
    have hpos : (i:ℝ)≤Seg.startPos seg ∧ (Seg.startPos seg:ℝ)≤ i+W := by
      exact ⟨by exact_mod_cast hseg.2.2.1,by exact_mod_cast hseg.2.2.2.le⟩
    have hh := full_loss_of_family ν b d K κ z i B (a/8) anchor (q*w) hκ hW hL htimes
      hAbs hc ω hg (fun j=>by simpa only [Evt,neg_div] using mem_iInter.mp hl j) seg hseg.1 hseg.2.1 hpos
    exact (not_lt_of_ge hhS) hh
  exact hJ.trans (measureReal_mono (μ:=P) hsub)

#print axioms uniform_full_time_loss_compact
end KpzJumpAudit.FiniteLPP
