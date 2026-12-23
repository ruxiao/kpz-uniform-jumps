import JumpStripCoveredScore

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Deterministic full-duration reduction. If the central high path
exists, penalized confinement locates every slice start. The same
family bounds both unpenalized remainder segments. -/
theorem full_loss_of_family {N T L k u m : ℕ} (μ : Measure ℝᵒᵈ)
    (b d K κ z x0 B loss : ℝ) (i : Fin k→ℕ) (w : ℕ)
    (hκ : 0<κ) (hW : 0<timeWidth T μ b d K)
    (hL : z+B≤κ*L)
    (ht : u+k*m≤T)
    (habsorb : -(k:ℝ)*loss+2*z*timeScale T μ b d < -B*timeScale T μ b d)
    (hcover : ∀ j : Fin k, ∀ x : ℕ,
      (let v := (preferredPos T μ b d:ℝ)/T
       let W := timeWidth T μ b d K
       x0-L*W≤(x:ℝ)-v*(u+j.val*m) ∧ (x:ℝ)-v*(u+j.val*m)≤x0+((L:ℝ)+1)*W) →
      i j≤x ∧ x < i j+w)
    (ω : Site N→ℝᵒᵈ)
    (hgood : ω∈goodStripFamily N T μ b d K κ z x0 (timeWidth T μ b d K) L)
    (hloss : ∀ j : Fin k, ω∈(segEvent N (middleWindowPred (u+j.val*m) m (i j) w false) b d (-loss))ᶜ)
    (a : Segment N) (ha0 : Seg.startTime a=0) (haT : Seg.len a=T)
    (haX : x0≤(Seg.startPos a:ℝ) ∧ (Seg.startPos a:ℝ)≤x0+timeWidth T μ b d K) :
    Seg.score a ω b d < -B*timeScale T μ b d := by
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  have hWr : 0<(W:ℝ) := by exact_mod_cast hW
  by_contra! hhigh
  obtain ⟨p,hp⟩ := endpointScore_attained ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d
  change Seg.score a ω b d=prefixScore (Seg.env a ω) b d p (Seg.len a) at hp
  rw [hp] at hhigh
  have hcentral : ω∈(normalizedStartStrip N T μ b d K κ x0 z)ᶜ := by
    have h := goodStripFamily_at N T μ b d K κ z x0 W L L hgood (by omega)
    simpa using h
  have hstart : x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+W := by
    rw [Seg.pathMoving_zero,ha0];simpa using haX
  have hT : Seg.endTime a≤T := by unfold Seg.endTime;omega
  have ht' : u+k*m≤Seg.len a := by omega
  have hconf (t : ℕ) (h : t≤Seg.len a) :
      x0-L*W≤Seg.pathMoving a p v t ∧ Seg.pathMoving a p v t≤x0+((L:ℝ)+1)*W := by
    have hc := startStrip_high_path_confines μ b d K κ x0 z B hκ hW hcentral a p hT hstart hhigh t h
    have hL' : (z+B)/κ≤L := (div_le_iff₀ hκ).mpr (by simpa [mul_comm] using hL)
    have hr := abs_le.mp (hc.trans (mul_le_mul_of_nonneg_right hL' hWr.le))
    constructor <;> linarith only [hstart.1,hstart.2,hr.1,hr.2]
  have hseg (t s : ℕ) (hts : t≤s) (hs : s≤Seg.len a) :
      Seg.score (Seg.subSegment a p t s hts hs) ω b d≤z*A := by
    apply goodStripFamily_segment_upper μ b d K κ z x0 hW hgood
    · change Seg.startTime a+t+(s-t)≤T
      omega
    · dsimp only
      change x0-L*W≤movingStart v (Seg.subSegment a p t s hts hs) ∧
        movingStart v (Seg.subSegment a p t s hts hs)≤x0+((L:ℝ)+1)*W
      rw [(Seg.subSegment_moving a p v t s hts hs).1]
      exact hconf t (hts.trans hs)
  have hslices (j : ℕ) (hj : j<k) :
      Seg.score (Seg.subSegment a p (u+j*m) (u+(j+1)*m) (by nlinarith)
        (by have H := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj);rw [Nat.succ_eq_add_one] at H;omega)) ω b d≤-loss := by
    let r : Fin k := ⟨j,hj⟩
    have h₁ : u+j*m≤u+(j+1)*m := by nlinarith
    have h₂ : u+(j+1)*m≤Seg.len a := by have H := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj);rw [Nat.succ_eq_add_one] at H;omega
    let c := Seg.subSegment a p (u+j*m) (u+(j+1)*m) h₁ h₂
    have hcTime : Seg.startTime c=u+j*m := by change Seg.startTime a+(u+j*m)=_;omega
    have hcLen : Seg.len c=m := by change u+(j+1)*m-(u+j*m)=m;ring_nf;omega
    have hcStart := hconf (u+j*m) (h₁.trans h₂)
    have he : movingStart v c=Seg.pathMoving a p v (u+j*m) :=
      (Seg.subSegment_moving a p v _ _ h₁ h₂).1
    have hcov : i r≤Seg.startPos c ∧ Seg.startPos c < i r+w := by
      apply hcover r
      change x0-L*W≤(Seg.startPos c:ℝ)-v*(u+j*m) ∧ (Seg.startPos c:ℝ)-v*(u+j*m)≤x0+((L:ℝ)+1)*W
      have htR : (Seg.startTime c:ℝ)=(u:ℝ)+j*m := by exact_mod_cast hcTime
      rw [← htR]
      change x0-L*W≤movingStart v c ∧ movingStart v c≤x0+((L:ℝ)+1)*W
      rw [he];exact hcStart
    have hc : middleWindowPred (u+r.val*m) m (i r) w false c := ⟨hcTime,hcLen,hcov⟩
    by_contra! hh
    exact hloss r ⟨c,hc,hh.le⟩
  have h := Seg.repeated_middle_loss a p u k m ht' ω b d loss (z*A) (z*A) hslices
    (hseg 0 u (by omega) (by omega)) (hseg (u+k*m) (Seg.len a) ht' le_rfl)
  change -(k:ℝ)*loss+2*z*A < -B*A at habsorb
  change -B*A≤prefixScore (Seg.env a ω) b d p (Seg.len a) at hhigh
  linarith

#print axioms full_loss_of_family
end KpzJumpAudit.FiniteLPP
