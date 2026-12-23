import JumpActualWindowTranslate
import JumpVisitorGrid
import JumpVisitWindowOrder

set_option maxHeartbeats 1000000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def visitorTraceBad {ι : Type*} {Bm : ℝ} (slope : ι→ℝ)
  (f : ∀ j,UniformTilt Bm (slope j)) (t : ℤ) (T : ℕ) (v L U b d A D S : ℝ) : Set Environment :=
  {ω | ∃ j,∃ x : ℤ,
    let F := fun q=>(f j).profile q ω
    (∃ k≤ T,L≤ (backTrace F k t x:ℝ)-v*((t:ℝ)-k) ∧
        (backTrace F k t x:ℝ)-v*((t:ℝ)-k)≤ U) ∧
    ¬((∀ u w : ℕ,u≤ T→w≤ T→ |((backTrace F (T-u) t x:ℝ)-v*u)-
      ((backTrace F (T-w) t x:ℝ)-v*w)|≤ D) ∧
      |actualTraceScore ω F b d T t x|/A≤ S)}

theorem good_window_endpoint_diameter (F : ℤ→Row) (T : ℕ) (t x : ℤ) (v D : ℝ)
    (h : ∀ u w : ℕ,u≤ T→w≤ T→ |((backTrace F (T-u) t x:ℝ)-v*u)-
      ((backTrace F (T-w) t x:ℝ)-v*w)|≤ D) :
    ∀ k≤ T, |(backTrace F k t x:ℝ)-v*((t:ℝ)-k)-((x:ℝ)-v*t)|≤ D := by
  intro k hk
  have hh := h (T-k) T (by omega) le_rfl
  rw [Nat.sub_sub_self hk,Nat.sub_self] at hh
  change |((backTrace F k t x:ℝ)-v*(↑(T-k):ℝ))-((x:ℝ)-v*T)|≤ D at hh
  rw [Nat.cast_sub hk] at hh
  convert hh using 2 <;> ring

theorem actual_visitor_window_bound {ι : Type*} [Countable ι] {Bm : ℝ}
  (slope : ι→ℝ) (f : ∀ k,UniformTilt Bm (slope k)) (lo hi : ι)
  (horder : ∀ k,slope lo≤ slope k ∧ slope k≤ slope hi)
  (t : ℤ) (T W m : ℕ) (hW : 0<W) (v L U b d A R S B : ℝ)
  (hR : 0≤ R) (hwidth : U-L≤ (m:ℝ)*W)
  (H : ∀ j : ℤ,(LPP.iid LPP.uniformWeights).real
      (traceWindowBad slope f j t W T v b d A (R*W) S)≤ B) :
  (LPP.iid LPP.uniformWeights).real
    (visitorTraceBad slope f t T v L U b d A (R*W) S)≤ (2*R+m+5)*B := by
  let μ := LPP.iid LPP.uniformWeights
  obtain ⟨j,M,hM,hMb,hleft,hright,hcover⟩ := visitor_grid W m hW (L+v*t) (U+v*t) R hR (by linarith)
  let E : Fin M→Set Environment := fun k=>traceWindowBad slope f (j+(k.val:ℤ)*W) t W T v b d A (R*W) S
  have hB : 0≤ B := (measureReal_nonneg (μ:=μ) (s:=traceWindowBad slope f j t W T v b d A (R*W) S)).trans (H j)
  have hpair : ∀ᵐ ω ∂μ,∀ k,∀ q x : ℤ,
    (f lo).profile q ω x-(f lo).profile q ω (x-1)≤(f k).profile q ω x-(f k).profile q ω (x-1) ∧
    (f k).profile q ω x-(f k).profile q ω (x-1)≤(f hi).profile q ω x-(f hi).profile q ω (x-1) := by
    rw [ae_all_iff]
    intro k
    filter_upwards [actual_uniform_tilt_pair (f lo) (f k) (horder k).1,
      actual_uniform_tilt_pair (f k) (f hi) (horder k).2] with ω H1 H2 q x
    have hh1 := H1 q (x-1)
    have hh2 := H2 q (x-1)
    simpa only [sub_add_cancel] using And.intro hh1 hh2
  have hsub : visitorTraceBad slope f t T v L U b d A (R*W) S ≤ᵐ[μ] ⋃ k,E k := by
    filter_upwards [hpair] with ω hp hω
    by_contra hnot
    have hg (x : ℤ) (hx : j≤ x) (hx' : x≤ j+(M:ℤ)*W) (l : ι) :
      let F := fun q=>(f l).profile q ω
      ((∀ u w : ℕ,u≤ T→w≤ T→ |((backTrace F (T-u) t x:ℝ)-v*u)-
      ((backTrace F (T-w) t x:ℝ)-v*w)|≤ R*W) ∧
      |actualTraceScore ω F b d T t x|/A≤ S) := by
      obtain ⟨k,hk,hk'⟩ := hcover x hx hx'
      apply not_not.mp
      intro hb
      exact hnot (mem_iUnion.mpr ⟨k,⟨l,x,hk,hk',hb⟩⟩)
    let y := j+(M:ℤ)*W
    have hjy : j≤ y := by
      dsimp [y]
      have h : 0 ≤ (M:ℤ)*W := by positivity
      omega
    let F := fun q=>(f lo).profile q ω
    let J := fun q=>(f hi).profile q ω
    have hlow := (test_terminal_avoidance J T t j v L U (R*W)
      (good_window_endpoint_diameter J T t j v (R*W) (hg j le_rfl hjy hi).1)).1 (by linarith)
    have hhigh := (test_terminal_avoidance F T t y v L U (R*W)
      (good_window_endpoint_diameter F T t y v (R*W) (hg y hjy le_rfl lo).1)).2 (by dsimp [y];linarith)
    obtain ⟨k,x,hvisit,hbad⟩ := hω
    let G := fun q=>(f k).profile q ω
    have Hx := visitor_terminal_between F G J (fun q x=>(hp k q x).1)
      (fun q x=>(hp k q x).2) T t x j y v L U hlow hhigh hvisit
    exact hbad (hg x Hx.1.le Hx.2.le k)
  have hle := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
    (measureReal_iUnion_fintype_le E)
  refine hle.trans ?_
  calc
    ∑ k, μ.real (E k)≤∑ _k : Fin M,B := Finset.sum_le_sum (fun k _=>H _)
    _=(M:ℝ)*B := by simp
    _≤(2*R+m+5)*B := mul_le_mul_of_nonneg_right hMb hB

#print axioms good_window_endpoint_diameter
#print axioms actual_visitor_window_bound
end KpzJumpAudit.FiniteLPP
