import JumpPieceCertificate

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem Seg.pathMoving_radius {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (v : ℝ) (hv : 0≤v ∧ v≤1) (i : ℕ) (hi : i≤Seg.len a) :
    |Seg.pathMoving a p v i-Seg.pathMoving a p v 0| ≤ (i:ℝ) := by
  have h1 : ((vertex p i).2.val:ℝ) ≤ (i:ℝ) := by exact_mod_cast vertex_x_le_time p i hi
  have h2 : 0≤((vertex p i).2.val:ℝ) := Nat.cast_nonneg _
  unfold Seg.pathMoving
  rw [vertex_start_x]
  simp only [Nat.cast_zero,add_zero]
  rw [abs_le]
  have hl := mul_nonneg hv.1 (Nat.cast_nonneg (α := ℝ) i)
  have hh := mul_le_mul_of_nonneg_right hv.2 (Nat.cast_nonneg (α := ℝ) i)
  constructor <;> nlinarith only [hl,hh,h1,h2]

theorem cellValid_of_moving_range (N T q W : ℕ) (hWq : 0<q*W) (x : ℝ)
    (hlo : 8*(q:ℝ)*W+2*W≤x) (hhi : x≤(N:ℝ)-T-16*(q:ℝ)*W) :
    cellValid N T q W (cellIndex (8*(q:ℝ)*W) x) := by
  let R := 8*(q:ℝ)*W
  let z := cellIndex R x
  have hR : 0<R := by
    have h : (0:ℝ)<(q:ℝ)*W := by exact_mod_cast hWq
    unfold R
    nlinarith only [h]
  have h0 := Int.floor_le (x/R)
  have h1 := Int.lt_floor_add_one (x/R)
  change (z:ℝ)≤x/R at h0
  change x/R<(z:ℝ)+1 at h1
  have h2 := (le_div_iff₀ hR).mp h0
  have h3 := (div_lt_iff₀ hR).mp h1
  have ho : 0≤cellOffset q W z := by
    have hh : (0:ℝ)≤(z:ℝ)*R-2*W := by change R+2*(W:ℝ)≤x at hlo; nlinarith only [hlo,h3]
    unfold cellOffset
    exact_mod_cast (show (0:ℝ)≤(z:ℝ)*(8*(q:ℝ)*W)-2*W from hh)
  have he : (((cellOffset q W z).toNat:ℕ):ℝ)=(z:ℝ)*R-2*W := by
    have h : ((cellOffset q W z).toNat:ℤ)=cellOffset q W z := Int.toNat_of_nonneg ho
    have hh : (((cellOffset q W z).toNat:ℕ):ℝ)=(z:ℝ)*(8*(q:ℝ)*W)-2*W := by
      exact_mod_cast (show ((cellOffset q W z).toNat:ℤ)=z*(8*q*W:ℕ)-2*W from h)
    exact hh
  refine ⟨ho,?_⟩
  change (cellOffset q W z).toNat+T+16*(q*W)≤N
  exact_mod_cast (show (((cellOffset q W z).toNat:ℕ):ℝ)+T+16*((q:ℝ)*W)≤N by
    rw [he];linarith only [h2,hhi,Nat.cast_nonneg (α := ℝ) W])

theorem cellIndex_start_pair (R x y W : ℝ) (hR : 0<R) (hW : W≤R) (hxy : x≤y ∧ y≤x+W) :
    cellIndex R y=cellIndex R x ∨ cellIndex R y=cellIndex R x+1 := by
  have h0 := Int.floor_mono (div_le_div_of_nonneg_right hxy.1 hR.le)
  have h1 : y/R≤x/R+1 := by
    have hy : y≤x+R := by linarith only [hxy.2,hW]
    have h := div_le_div_of_nonneg_right hy hR.le
    rw [add_div,div_self hR.ne'] at h
    exact h
  have h2 := Int.floor_mono h1
  rw [show x/R+1=x/R+(1:ℤ) by norm_num,Int.floor_add_intCast] at h2
  unfold cellIndex
  omega

/-- A deterministic padding margin suffices simultaneously for every
actual path in a fixed moving window. No probability or fluctuation
hypothesis enters this reduction. -/
theorem stripPadding (N T q : ℕ) (μ : Measure ℝᵒᵈ) (b d K : ℝ)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (x0 : ℝ) (hT : Seg.endTime a≤T)
    (hvel : let v := (preferredPos T μ b d:ℝ)/T;0≤v ∧ v≤1)
    (hq : 1≤q) (hW : 1≤timeWidth T μ b d K)
    (hlo : let W := timeWidth T μ b d K;8*(q:ℝ)*W+2*W+2*T≤x0)
    (hhi : let W := timeWidth T μ b d K;x0+W≤(N:ℝ)-3*T-16*(q:ℝ)*W)
    (hstart : let W := timeWidth T μ b d K;let v := (preferredPos T μ b d:ℝ)/T
      x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+W) :
    let W := timeWidth T μ b d K
    let R := 8*(q:ℝ)*W
    let v := (preferredPos T μ b d:ℝ)/T
    let base := cellIndex R x0
    (∀ i,i≤Seg.len a → T≤Seg.startPos a+(vertex p i).2.val ∧ Seg.startPos a+(vertex p i).2.val+T≤N) ∧
    (∀ i,i≤Seg.len a → cellValid N T q W (cellIndex R (Seg.pathMoving a p v i))) ∧
    (cellIndex R (Seg.pathMoving a p v 0)=base ∨ cellIndex R (Seg.pathMoving a p v 0)=base+1) := by
  dsimp only at hvel hlo hhi hstart ⊢
  let W := timeWidth T μ b d K
  let R := 8*(q:ℝ)*W
  let v := (preferredPos T μ b d:ℝ)/T
  have hqW : 0<q*W := Nat.mul_pos (by omega) (by omega)
  have hqW' : (0:ℝ)<(q:ℝ)*W := by exact_mod_cast hqW
  have hR : 0<R := by unfold R;nlinarith only [hqW']
  have bounds (i : ℕ) (hi : i≤Seg.len a) :
      R+2*(W:ℝ)+T≤Seg.pathMoving a p v i ∧ Seg.pathMoving a p v i≤(N:ℝ)-2*T-16*(q:ℝ)*W := by
    have hh := Seg.pathMoving_radius a p v hvel i hi
    rw [abs_le] at hh
    have hiT : i≤T := by unfold Seg.endTime at hT;omega
    have hiT' : (i:ℝ)≤T := by exact_mod_cast hiT
    change R+2*(W:ℝ)+2*T≤x0 at hlo
    change x0+W≤(N:ℝ)-3*T-16*(q:ℝ)*W at hhi
    change x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+W at hstart
    exact ⟨by linarith only [hlo,hstart.1,hh.1,hiT'],by linarith only [hhi,hstart.2,hh.2,hiT']⟩
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨h1,h2⟩ := bounds i hi
    have ht : Seg.startTime a+i≤T := by unfold Seg.endTime at hT;omega
    have ht' : (Seg.startTime a:ℝ)+i≤T := by exact_mod_cast ht
    have hnon : 0≤v*((Seg.startTime a:ℝ)+i) := by
      change 0≤v ∧ v≤1 at hvel
      exact mul_nonneg hvel.1 (by positivity)
    have hup : v*((Seg.startTime a:ℝ)+i)≤T := by
      change 0≤v ∧ v≤1 at hvel
      exact (mul_le_mul_of_nonneg_right hvel.2 (by positivity)).trans (by linear_combination ht')
    unfold Seg.pathMoving at h1 h2
    refine ⟨?_,?_⟩
    · exact_mod_cast (show (T:ℝ)≤(Seg.startPos a:ℝ)+(vertex p i).2.val by linarith only [h1,hnon,hR,Nat.cast_nonneg (α := ℝ) W])
    · exact_mod_cast (show (Seg.startPos a:ℝ)+(vertex p i).2.val+T≤N by linarith only [h2,hup,hqW'.le])
  · intro i hi
    obtain ⟨h1,h2⟩ := bounds i hi
    exact cellValid_of_moving_range N T q W hqW _ (by linarith only [h1,Nat.cast_nonneg (α := ℝ) T])
      (by linarith only [h2,Nat.cast_nonneg (α := ℝ) T])
  · have hWR : (W:ℝ)≤R := by
      have hq' : (1:ℝ)≤q := by exact_mod_cast hq
      unfold R
      nlinarith [mul_nonneg (show (0:ℝ)≤q-1 by linarith) (Nat.cast_nonneg (α := ℝ) W)]
    exact cellIndex_start_pair R x0 (Seg.pathMoving a p v 0) W hR hWR hstart

#print axioms stripPadding
end KpzJumpAudit.FiniteLPP
