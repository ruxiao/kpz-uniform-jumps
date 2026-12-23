import JumpStripCoveredScore

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- If a full preferred path is high and the corridor's strips are
good, each of its complete duration-h slices is high in its own
translated starting window. This is the deterministic inclusion
required in the lower-power proof of §18. -/
theorem high_full_path_all_windows {N T L k h : ℕ} (μ : Measure ℝᵒᵈ)
    (b d K κ z x0 B loss : ℝ) (i : ℕ→ℕ) (w : ℕ)
    (hκ : 0<κ) (hW : 0<timeWidth T μ b d K) (hL : z+B≤κ*L)
    (ht : k*h≤T) (hLoss : (B+2*z)*timeScale T μ b d≤loss)
    (hcover : ∀ j<k, ∀ x : ℕ,
      (let v := (preferredPos T μ b d:ℝ)/T
       let W := timeWidth T μ b d K
       x0-L*W≤(x:ℝ)-v*(j*h) ∧ (x:ℝ)-v*(j*h)≤x0+((L:ℝ)+1)*W) →
      i j≤x ∧ x < i j+w)
    (ω : Site N→ℝᵒᵈ)
    (hgood : ω∈goodStripFamily N T μ b d K κ z x0 (timeWidth T μ b d K) L)
    (a : Segment N) (ha0 : Seg.startTime a=0) (haT : Seg.len a=T)
    (haX : x0≤(Seg.startPos a:ℝ) ∧ (Seg.startPos a:ℝ)≤x0+timeWidth T μ b d K)
    (hhigh : -B*timeScale T μ b d≤Seg.score a ω b d) :
    ∀ j<k,ω∈segEvent N (middleWindowPred (j*h) h (i j) w false) b d (-loss) := by
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  have hWr : 0<(W:ℝ) := by exact_mod_cast hW
  obtain ⟨p,hp⟩ := endpointScore_attained ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d
  change Seg.score a ω b d=prefixScore (Seg.env a ω) b d p (Seg.len a) at hp
  rw [hp] at hhigh
  have hcentral : ω∈(normalizedStartStrip N T μ b d K κ x0 z)ᶜ := by
    have h := goodStripFamily_at N T μ b d K κ z x0 W L L hgood (by omega)
    simpa using h
  have hstart : x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+W := by
    rw [Seg.pathMoving_zero,ha0];simpa using haX
  have hT : Seg.endTime a≤T := by unfold Seg.endTime;omega
  have hconf (t : ℕ) (h : t≤Seg.len a) :
      x0-L*W≤Seg.pathMoving a p v t ∧ Seg.pathMoving a p v t≤x0+((L:ℝ)+1)*W := by
    have hc := startStrip_high_path_confines μ b d K κ x0 z B hκ hW hcentral a p hT hstart hhigh t h
    have hL' : (z+B)/κ≤L := (div_le_iff₀ hκ).mpr (by simpa [mul_comm] using hL)
    have hr := abs_le.mp (hc.trans (mul_le_mul_of_nonneg_right hL' hWr.le))
    constructor <;> linarith only [hstart.1,hstart.2,hr.1,hr.2]
  have hseg (t s : ℕ) (hts : t≤s) (hs : s≤Seg.len a) :
      prefixScore (Seg.env a ω) b d p s-prefixScore (Seg.env a ω) b d p t≤z*A := by
    apply (Seg.subSegment_score_ge a p t s hts hs ω b d).trans
    apply goodStripFamily_segment_upper μ b d K κ z x0 hW hgood
    · change Seg.startTime a+t+(s-t)≤T
      omega
    · dsimp only
      change x0-L*W≤movingStart v (Seg.subSegment a p t s hts hs) ∧
        movingStart v (Seg.subSegment a p t s hts hs)≤x0+((L:ℝ)+1)*W
      rw [(Seg.subSegment_moving a p v t s hts hs).1]
      exact hconf t (hts.trans hs)
  intro j hj
  have h₁ : j*h≤(j+1)*h := Nat.mul_le_mul_right h (by omega)
  have h₂ : (j+1)*h≤Seg.len a := by rw [haT];exact (Nat.mul_le_mul_right h (by omega)).trans ht
  let c := Seg.subSegment a p (j*h) ((j+1)*h) h₁ h₂
  have hcTime : Seg.startTime c=j*h := by change Seg.startTime a+j*h=_;omega
  have hcLen : Seg.len c=h := by change (j+1)*h-j*h=h;ring_nf;omega
  have hcs := hconf (j*h) (h₁.trans h₂)
  have he : movingStart v c=Seg.pathMoving a p v (j*h) := (Seg.subSegment_moving a p v _ _ h₁ h₂).1
  have hcStart : i j≤Seg.startPos c ∧ Seg.startPos c < i j+w := by
    apply hcover j hj
    change x0-L*W≤(Seg.startPos c:ℝ)-v*(j*h) ∧ (Seg.startPos c:ℝ)-v*(j*h)≤x0+((L:ℝ)+1)*W
    have htR : (Seg.startTime c:ℝ)=(j:ℝ)*h := by exact_mod_cast hcTime
    rw [←htR]
    change x0-L*W≤movingStart v c ∧ movingStart v c≤x0+((L:ℝ)+1)*W
    rw [he];exact hcs
  refine ⟨c,⟨hcTime,hcLen,hcStart⟩,?_⟩
  have hpre := hseg 0 (j*h) (by omega) (h₁.trans h₂)
  have hsuf := hseg ((j+1)*h) (Seg.len a) h₂ le_rfl
  rw [prefix_zero,sub_zero] at hpre
  have Hslice : -loss≤prefixScore (Seg.env a ω) b d p ((j+1)*h)-prefixScore (Seg.env a ω) b d p (j*h) := by
    linarith only [hhigh,hpre,hsuf,hLoss]
  exact Hslice.trans (Seg.subSegment_score_ge a p (j*h) ((j+1)*h) h₁ h₂ ω b d)

#print axioms high_full_path_all_windows
end KpzJumpAudit.FiniteLPP
