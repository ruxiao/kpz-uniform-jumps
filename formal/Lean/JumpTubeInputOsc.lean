import JumpTerminalBadMeas

noncomputable section
open MeasureTheory Set Real LPP.Stationary LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- Either optimizing endpoint lies within R+2W of the preferred
displacement. The input correction is thus bounded by the centered
stationary oscillation on that deterministic interval. -/
theorem terminalJ_V_good_diff {N T t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hp : j+h≤N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (p q K κ z : ℝ) (hK : 3≤K) (hT : 0<T) (hh : h≤T) (s : State)
    (hgood : s ∉ terminalBad (T:=T) ht hj hp μ p q K κ z) :
    let W := timeWidth T μ q (p-q) K
    let R := (6*z/κ+1)*W
    let k := ⌈R+2*W⌉₊
    |terminalMaxScore ht hj hp p q μ true s-terminalMaxScore ht hj hp p q μ false s|≤
      centeredMax p q (reflectedAt t (j-preferredPos h μ q (p-q))) (1,-1) k s := by
  let W := timeWidth T μ q (p-q) K
  let R := (6*z/κ+1)*W
  let v := (preferredPos T μ q (p-q):ℝ)/T
  let k := ⌈R+2*W⌉₊
  let c := preferredPos h μ q (p-q)
  let x := reflectedAt t (j-c)
  let B := centeredMax p q x (1,-1) k s
  have hc := preferredPos_le h μ q (p-q)
  have hDrift := preferredPos_linear_drift T hT μ hμ q (p-q) K hK h hh
  have hopt (u : Bool) (y : Fin (h+1))
      (hy : terminalScore ht hj hp p q μ u s y=terminalMaxScore ht hj hp p q μ u s) :
      |stationaryInput p q (terminalSeg N t h j ht hj hp y) (j-c) s|≤B := by
    let a := terminalSeg N t h j ht hj hp y
    obtain ⟨P,hP⟩ := endpointScore_attained y (Seg.env a (fromStationary N s)) q (p-q)
    let P' : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ := P
    have hg := not_not.mp hgood u
    have H := hg.2.2 y P hy hP.symm h 0 le_rfl (Nat.zero_le _)
    have hD : Seg.pathMoving a P' v h-Seg.pathMoving a P' v 0=(y.val:ℝ)-v*h := by
      have H0 := Seg.pathMoving_zero a P' v
      have H1 := Seg.pathMoving_last a P' v
      change Seg.pathMoving a P' v h=_ at H1
      rw [H1,H0,terminalSeg_end]
      change (j:ℝ)-v*((t+h:ℕ):ℝ)-(((j-y.val:ℕ):ℝ)-v*t)=_
      rw [Nat.cast_sub (by omega : y.val≤ j)]
      push_cast;ring
    change |Seg.pathMoving a P' v h-Seg.pathMoving a P' v 0|≤R at H
    rw [hD] at H
    have hdist : |(y.val:ℝ)-c|≤R+2*W := by
      have H1 := abs_add_le ((y.val:ℝ)-v*h) (v*h-(c:ℝ))
      have H2 : |v*h-(c:ℝ)|≤2*W := by rw [abs_sub_comm];exact hDrift
      rw [show (y.val:ℝ)-v*h+(v*h-c)=(y.val:ℝ)-c by ring] at H1
      linarith only [H,H1,H2]
    have hk : |(y.val:ℤ)-c|≤(k:ℤ) := by
      have hceil := Nat.le_ceil (R+2*W)
      have HH : |(y.val:ℝ)-c|≤(k:ℝ) := hdist.trans hceil
      exact_mod_cast HH
    have hpos : reflectedAt t (j-y.val)=x+((y.val:ℤ)-c) • ((1:ℤ),(-1:ℤ)) := by
      unfold x
      rw [reflectedAt_diff t (j-c) (j-y.val)]
      congr 2
      omega
    have HH := le_centeredMax p q x (1,-1) hk s
    change |centered p q (reflectedAt t (j-y.val)) x s|≤B
    rw [hpos,centered_swap,abs_neg]
    exact HH
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (h+1))).Nonempty)
    (terminalScore ht hj hp p q μ true s)
  obtain ⟨y',_,hy'⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (h+1))).Nonempty)
    (terminalScore ht hj hp p q μ false s)
  have hY := hopt true y hy.symm
  have hY' := hopt false y' hy'.symm
  have h1 := terminalScore_le_max ht hj hp p q μ false s y
  have h2 := terminalScore_le_max ht hj hp p q μ true s y'
  change terminalMaxScore ht hj hp p q μ true s=_ at hy
  change terminalMaxScore ht hj hp p q μ false s=_ at hy'
  rw [hy] at h2
  rw [hy'] at h1
  change Seg.score (terminalSeg N t h j ht hj hp y') (fromStationary N s) q (p-q)+
      stationaryInput p q (terminalSeg N t h j ht hj hp y') (j-c) s ≤
    Seg.score (terminalSeg N t h j ht hj hp y) (fromStationary N s) q (p-q)+
      stationaryInput p q (terminalSeg N t h j ht hj hp y) (j-c) s at h2
  change Seg.score (terminalSeg N t h j ht hj hp y) (fromStationary N s) q (p-q)+0 ≤
    Seg.score (terminalSeg N t h j ht hj hp y') (fromStationary N s) q (p-q)+0 at h1
  change |terminalMaxScore ht hj hp p q μ true s-terminalMaxScore ht hj hp p q μ false s|≤B
  rw [hy,hy']
  change |(Seg.score (terminalSeg N t h j ht hj hp y) (fromStationary N s) q (p-q)+
      stationaryInput p q (terminalSeg N t h j ht hj hp y) (j-c) s)-
       (Seg.score (terminalSeg N t h j ht hj hp y') (fromStationary N s) q (p-q)+0)|≤B
  rw [abs_le]
  constructor
  · linarith only [h2,(abs_le.mp hY').1]
  · linarith only [h1,(abs_le.mp hY).2]

#print axioms terminalJ_V_good_diff
end KpzJumpAudit.FiniteLPP
