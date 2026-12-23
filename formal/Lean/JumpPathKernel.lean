import JumpTimedBin
import JumpKernelProduct

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def cutBin (W c s : ℝ) (n : ℕ) (x : ℕ) : ℤ := ⌊((x:ℝ)-s-(n:ℝ)*c)/W⌋

theorem cutBin_bounds (W c s : ℝ) (hW : 0<W) (n x : ℕ) :
    s+(n:ℝ)*c+(cutBin W c s n x:ℝ)*W≤(x:ℝ) ∧
    (x:ℝ)≤s+(n:ℝ)*c+((cutBin W c s n x:ℝ)+1)*W := by
  have h := Int.floor_le (((x:ℝ)-s-(n:ℝ)*c)/W)
  have h' := Int.lt_floor_add_one (((x:ℝ)-s-(n:ℝ)*c)/W)
  change (cutBin W c s n x:ℝ)≤_ at h
  change _<(cutBin W c s n x:ℝ)+1 at h'
  have hl := (le_div_iff₀ hW).mp h
  have hu := (div_lt_iff₀ hW).mp h'
  constructor <;> linarith

def actualMatrix (N T : ℕ) (W c s b d θ A : ℝ)
    (n : ℕ) (i j : ℤ) (ω : Site N → ℝᵒᵈ) : ℝ :=
  binWeight N (timedBinPair (n*T) T W c (s+(n:ℝ)*c) j i) b d θ A ω

theorem actualMatrix_nonneg (N T : ℕ) (W c s b d θ A : ℝ) (n : ℕ) (i j : ℤ) (ω : Site N → ℝᵒᵈ) :
    0≤actualMatrix N T W c s b d θ A n i j ω := binWeight_nonneg .. 

theorem actual_path_kernel_bound (N T m : ℕ) (hT : 0<T) (W c b d θ A : ℝ)
    (hW : 0<W) (hθ : 0≤θ) (hA : 0<A)
    (a : Segment N) (ht : Seg.startTime a=0) (hl : Seg.len a=m*T)
    (hpad : Seg.startPos a+2*(m*T)≤N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (ω : Site N → ℝᵒᵈ) (B : Finset ℤ)
    (hB : ∀ n≤m,cutBin W c (Seg.startPos a:ℝ) n
      (Seg.startPos a+(vertex p (n*T)).2.val) ∈ B) :
    Real.exp (θ*(prefixScore (Seg.env a ω) b d p (Seg.len a)/A)) ≤
      kernelChain B (fun n i j => actualMatrix N T W c (Seg.startPos a:ℝ) b d θ A n i j ω) m
        (cutBin W c (Seg.startPos a:ℝ) m (Seg.endPos a)) 0 := by
  let s : ℝ := Seg.startPos a
  let X (n : ℕ) := Seg.startPos a+(vertex p (n*T)).2.val
  let I (n : ℕ) := cutBin W c s n (X n)
  let M := fun n i j => actualMatrix N T W c s b d θ A n i j ω
  have hI0 : I 0=0 := by
    unfold I X cutBin s
    simp [vertex_start_x]
  have hIm : I m=cutBin W c s m (Seg.endPos a) := by
    unfold I X Seg.endPos
    have he := vertex_after_end p (m*T) (by omega)
    rw [he]
  have hbound : ∀ n≤m,Real.exp (θ*(prefixScore (Seg.env a ω) b d p (n*T)/A))≤
      kernelChain B M n (I n) 0 := by
    intro n hn
    induction n with
    | zero => simp [kernelChain,hI0,prefix_zero]
    | succ n ih =>
      have hnm : n≤m := by omega
      have hcut : (n+1)*T≤Seg.len a := by rw [hl];exact Nat.mul_le_mul_right T hn
      have hle : n*T≤(n+1)*T := Nat.mul_le_mul_right T (by omega)
      let q := Seg.subSegment a p (n*T) ((n+1)*T) hle hcut
      have hlen : Seg.len q=T := by
        change (n+1)*T-n*T=T
        rw [Nat.add_mul,one_mul];omega
      have htime : Seg.startTime q=n*T := by
        change Seg.startTime a+n*T=n*T
        omega
      have hx0 : Seg.startPos q=X n := rfl
      have hx1 : Seg.endPos q=X (n+1) := by
        change Seg.startPos a+(vertex p (n*T)).2.val+
          ((vertex p ((n+1)*T)).2.val-(vertex p (n*T)).2.val)=_
        have hh := vertex_displacement_bound p (n*T) ((n+1)*T) hle hcut
        unfold X;omega
      have hpq : Seg.startPos q+T≤N-n*T := by
        have h0 := vertex_x_le_time p (n*T) (hle.trans hcut)
        have hm := Nat.mul_le_mul_right T hnm
        have hh := hcut
        rw [hl,Nat.add_mul,one_mul] at hh
        rw [hx0]
        unfold X
        omega
      have h0 := cutBin_bounds W c s hW n (X n)
      have h1 := cutBin_bounds W c s hW (n+1) (X (n+1))
      have hP : timedBinPair (n*T) T W c (s+(n:ℝ)*c) (I n) (I (n+1)) q := by
        refine ⟨htime,hlen,hpq,?_,?_,?_,?_⟩
        · rw [hx0];exact h0.1
        · rw [hx0];exact h0.2
        · rw [hx1];unfold I;push_cast at h1;linarith only [h1.1]
        · rw [hx1];unfold I;push_cast at h1;linarith only [h1.2]
      have hp := Seg.subSegment_score_ge a p (n*T) ((n+1)*T) hle hcut ω b d
      let U := prefixScore (Seg.env a ω) b d p (n*T)
      let V := prefixScore (Seg.env a ω) b d p ((n+1)*T)
      have hscore : V≤U+Seg.score q ω b d := by change V-U≤Seg.score q ω b d at hp;linarith
      have hexp : Real.exp (θ*(V/A))≤Real.exp (θ*(U/A))*Real.exp (θ*(Seg.score q ω b d/A)) := by
        rw [←Real.exp_add,Real.exp_le_exp]
        have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hscore hA.le) hθ
        rw [add_div,mul_add] at hh
        exact hh
      have hstep := binWeight_ge N (timedBinPair (n*T) T W c (s+(n:ℝ)*c) (I n) (I (n+1)))
        b d θ A ω q hP
      change Real.exp (θ*(Seg.score q ω b d/A))≤M n (I (n+1)) (I n) at hstep
      have hind := ih hnm
      have hmul := mul_le_mul hstep hind (Real.exp_pos _).le (actualMatrix_nonneg N T W c s b d θ A n _ _ ω)
      change Real.exp (θ*(V/A))≤_
      rw [kernelChain]
      have hmem : I n∈B := hB n hnm
      have hsum := Finset.single_le_sum (f := fun k => M n (I (n+1)) k*kernelChain B M n k 0)
        (fun k _ => mul_nonneg (actualMatrix_nonneg N T W c s b d θ A n _ _ ω)
          (kernelChain_nonneg B M (fun k i j => actualMatrix_nonneg N T W c s b d θ A k i j ω) n k 0)) hmem
      exact hexp.trans ((by rw [mul_comm];exact hmul : _≤_).trans hsum)
  have h := hbound m le_rfl
  rw [hIm,←hl] at h
  exact h

#print axioms actual_path_kernel_bound
end KpzJumpAudit.FiniteLPP
