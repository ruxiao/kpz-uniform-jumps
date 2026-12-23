import JumpTubeTravel

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

namespace TubeScales
variable {a b Bm d e D z : ℝ} (P : TubeScales a b)
variable {m h : ℕ}

theorem travel_site (hd : d ∈ Icc a b) (he : e ∈ Icc a b)
    (hm : 0 < m) (hT : P.T₀ ≤ m) (he' : |e-d| ≤ P.δ/tubeA d m)
    (hD : 0 < D) (hz : 1 ≤ z) (f : UniformTilt Bm e) (x : ℤ)
    {ω : Environment} (hg : ω ∉ traceBad f (-(h:ℤ)) x m P.κ D z)
    (k : ℕ) (hk : 0 < k) :
    let y := backTrace (fun u => f.profile u ω) k (-(h:ℤ)) x
    |(y:ℝ) + uniformContact d * (↑(h+k:ℕ):ℝ)| ≤
      |(x:ℝ) + uniformContact d*h| + tubeRadius d m (P.spread D*z) (h+k) := by
  intro y
  let s := h+k
  let t := min s m
  let W := tubeW d t/t
  have hs : k ≤ s := Nat.le_add_left _ _
  have ht : 0 < t := by unfold t; omega
  have hw : 0 < W := div_pos (tubeW_pos _ _) (by positivity)
  have hK := P.Kpos
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hb : traceError f (-(h:ℤ)) x k ω ≤ D*z*(max 1 ((k:ℝ)/m))^P.κ*tubeW e k :=
    le_of_not_gt fun h' => hg ⟨k,h'⟩
  have htrav : traceError f (-(h:ℤ)) x k ω ≤ D*z*((P.K*P.Wratio)*(s*W)) := by
    rw [mul_assoc (D*z)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (P.Wtravel hd he hk hs hm he') (by positivity))
  have hv : |uniformContact d - uniformContact e| ≤ P.K*(P.K*W) := by
    rw [abs_sub_comm]
    have h' := (P.inverse d hd e he m hm hT he').1
    rw [mul_div_assoc] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (P.Wdrift hd ht (min_le_right _ _)) hK.le)
  have hv' : |(uniformContact d - uniformContact e)*k| ≤ P.K*(P.K*W)*(s*z) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
    exact mul_le_mul hv ((Nat.cast_le.mpr hs).trans
      (le_mul_of_one_le_right (by positivity) hz)) (by positivity) (by positivity)
  let A := (x:ℝ)+uniformContact d*h
  let E := (y:ℝ)-x+uniformContact e*k
  let G := (uniformContact d-uniformContact e)*k
  have hE : |E| ≤ D*z*((P.K*P.Wratio)*(s*W)) := htrav
  calc
    _ = |A+(E+G)| := by dsimp [A,E,G];push_cast; ring_nf
    _ ≤ |A| + (|E|+|G|) := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ |A| + (D*z*((P.K*P.Wratio)*(s*W)) + P.K*(P.K*W)*(s*z)) :=
      add_le_add le_rfl (add_le_add hE hv')
    _ = _ := by unfold A W t s tubeRadius spread;ring

def tubeLeft (d : ℝ) (h : ℕ) (D z : ℝ) : ℤ :=
  ⌊-uniformContact d*h - (P.spread D+1)*z*tubeW d h⌋
def tubeRight (d : ℝ) (h : ℕ) (D z : ℝ) : ℤ :=
  ⌈-uniformContact d*h + (P.spread D+1)*z*tubeW d h⌉

theorem inner_terminal (hd : d ∈ Icc a b) (he : e ∈ Icc a b)
    (hh : 0 < h) (hm : h ≤ m) (hT : P.T₀ ≤ m) (he' : |e-d| ≤ P.δ/tubeA d m)
    (hD : 0 < D) (hz : 1 ≤ z) (f : UniformTilt Bm e) (x : ℤ) (hx : x = -1 ∨ x = 0)
    {ω : Environment} (hg : ω ∉ traceBad f 0 x m P.κ D z) :
    backTrace (fun u => f.profile u ω) h 0 x ∈
      Icc (P.tubeLeft d h D z) (P.tubeRight d h D z) := by
  let y := backTrace (fun u => f.profile u ω) h 0 x
  have H := P.travel_site (h:=0) hd he (hh.trans_le hm) hT he' hD hz f x
    (ω:=ω) (by simpa using hg) h hh
  have hr : tubeRadius d m (P.spread D*z) h = P.spread D*z*tubeW d h := by
    unfold tubeRadius
    rw [min_eq_left hm]
    field_simp
  simp only [Nat.cast_zero,neg_zero,zero_add,mul_zero,add_zero,hr] at H
  have hx' : |(x:ℝ)| ≤ z*tubeW d h :=
    (show |(x:ℝ)| ≤ 1 by rcases hx with rfl | rfl <;> norm_num).trans (one_le_mul_of_one_le_of_one_le hz
      (tubeW_one _ _))
  obtain ⟨hlo,hhi⟩ := abs_le.mp H
  change y ∈ Icc _ _
  constructor
  · unfold tubeLeft
    apply Int.cast_le (R:=ℝ) |>.mp
    refine (Int.floor_le _).trans ?_
    unfold y
    linarith only [hlo,hx']
  · unfold tubeRight
    apply Int.cast_le (R:=ℝ) |>.mp
    refine le_trans ?_ (Int.le_ceil _)
    unfold y
    linarith only [hhi,hx']

theorem end_bound {x : ℤ} (hD : 0 < D) (hz : 1 ≤ z)
    (hx : x = P.tubeLeft d h D z ∨ x = P.tubeRight d h D z) :
    |(x:ℝ)+uniformContact d*h| ≤ (P.spread D+2)*z*tubeW d h := by
  have h₁ := one_le_mul_of_one_le_of_one_le hz (tubeW_one d h)
  have h₂ := mul_nonneg (P.spread_pos hD).le (show 0 ≤ z*tubeW d h by linarith)
  rcases hx with rfl | rfl
  · unfold tubeLeft
    rw [abs_le]
    generalize he : -uniformContact d * h - _ = u
    constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
  · unfold tubeRight
    rw [abs_le]
    generalize he : -uniformContact d * h + _ = u
    constructor <;> linarith [Int.le_ceil u, Int.ceil_lt_add_one u]

theorem envelope (hd : d ∈ Icc a b) (he : e ∈ Icc a b)
    (hh : 0 < h) (hm : h ≤ m) (hT : P.T₀ ≤ m) (he' : |e-d| ≤ P.δ/tubeA d m)
    (hD : 0 < D) (hz : 1 ≤ z) (f : UniformTilt Bm e) {x : ℤ}
    (hx : x = P.tubeLeft d h D z ∨ x = P.tubeRight d h D z)
    {ω : Environment} (hg : ω ∉ traceBad f (-(h:ℤ)) x m P.κ D z) :
    TraceInTube (pastTube d m h ((2*P.spread D+2)*z)) f.B ω (-(h:ℤ)) x := by
  intro k
  refine ⟨h+k,by omega,backTrace (fun u => f.profile u ω) k (-(h:ℤ)) x,?_,?_⟩
  · rw [show -(h:ℤ)-(k:ℤ) = -(↑(h+k:ℕ):ℤ) by omega]
    rfl
  have he₀ := P.end_bound hD hz hx
  have he₁ : |(x:ℝ)+uniformContact d*h| ≤ tubeRadius d m ((P.spread D+2)*z) (h+k) := by
    let s := h+k
    let t := min s m
    have ht : h ≤ t := le_min (by unfold s;omega) hm
    have ht' : (0:ℝ) < t := by exact_mod_cast hh.trans_le ht
    have hS := P.spread_pos hD
    have hz' : 0 < z := zero_lt_one.trans_le hz
    have hw := tubeW_pos d t
    apply he₀.trans
    refine (mul_le_mul_of_nonneg_left (tubeW_mono d ht) (by positivity)).trans ?_
    unfold tubeRadius
    apply (le_div_iff₀ ht').mpr
    rw [mul_right_comm _ (tubeW d t)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)) hw.le
  cases k with
  | zero =>
    simp only [backTrace,Nat.add_zero] at he₁ ⊢
    unfold tubeRadius at he₁ ⊢
    refine he₁.trans ?_
    have hS := P.spread_pos hD
    have hz' : 0 < z := zero_lt_one.trans_le hz
    have hw := tubeW_pos d (min h m)
    gcongr
    linarith
  | succ k =>
    have H := P.travel_site hd he (hh.trans_le hm) hT he' hD hz f x hg (k+1) (by omega)
    refine H.trans ((add_le_add he₁ le_rfl).trans_eq ?_)
    unfold tubeRadius
    ring

#print axioms travel_site
#print axioms inner_terminal
#print axioms envelope
end TubeScales
end KpzJumpAudit.FiniteLPP
