import JumpVisitorTraceCount
import JumpBirthTruncation

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP
variable {ι : Type*} {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j))

def visitorSplits (m : ℕ) (v L U : ℝ) (ω : Environment) : Finset (ℕ × ℤ) :=
  let S := activePaths (visitorCandidates (3*m) L U) (visitorEvent slope f (3*m) v L U) ω
  splitSites (S.image fun p => reverseTrace p m (2*m)) (2*m-m)

theorem visitorSplits_le (m : ℕ) (v L U : ℝ) (ω : Environment) :
    (visitorSplits slope f m v L U ω).card ≤
      visitorMiddle slope f (3*m) m (2*m) v L U ω :=
  (Nat.le_add_left _ _).trans (actual_split_count_bound
    (activePaths (visitorCandidates (3*m) L U) (visitorEvent slope f (3*m) v L U) ω) m (2*m))

/-- Each surviving birth in the middle third injects into a split of the
visiting paths.  The first differing parents are retained also at t=m+1. -/
theorem actualBirthAt_visitorSplit (i j : ι) (m k t : ℕ) (hkm : 2*m ≤ k)
    (ht : m < t) (ht' : t ≤ 2*m) (x : ℤ) (v L U : ℝ) (hv : 0 ≤ v ∧ v ≤ 1)
    (hwin : L ≤ (x:ℝ) - v*t ∧ (x:ℝ) - v*t ≤ U)
    (ω : Environment) (hω : ω ∈ actualBirthAt (f i).B (f j).B k t x) :
    (2*m-t,x) ∈ visitorSplits slope f m v L U ω := by
  let T := 3*m
  let l := T-t
  let a := 2*m-t
  have hl : l ≤ k := by dsimp [l,T]; omega
  have htT : t ≤ T := by dsimp [T]; omega
  have ha : a < 2*m-m := by dsimp [a]; omega
  have htr := actualBirthAt_truncate (f i).B (f j).B k l hl t x hω
  obtain ⟨y,hc,hx,hb⟩ := (actualBirthAt_trace (f i).B (f j).B l t x ω).mp htr
  have htL : (t:ℤ) + l = (T:ℤ) := by dsimp [l]; omega
  rw [htL] at hc hx
  let F := fun r : ι => fun q => (f r).profile q ω
  let p := fun r => forwardTrace (F r) T y
  change ∀ c ≤ l, backTrace (F i) c T y = backTrace (F j) c T y at hc
  change backTrace (F i) l T y = x at hx
  change pairBirth (F i) (F j) t x at hb
  have hi : p i t = x := hx
  have hj : p j t = x := (hc l le_rfl).symm.trans hx
  let S := activePaths (visitorCandidates T L U) (visitorEvent slope f T v L U) ω
  have hmem (r : ι) (hr : p r t = x) : p r ∈ S := by
    have hw : traceVisits T v L U (p r) := ⟨t,htT,by rwa [hr]⟩
    have he : p r T = y := by simp [p,forwardTrace,backTrace]
    refine Finset.mem_filter.mpr ⟨forwardTrace_mem_candidates T v L U hv (F r) y hw,hw,r,?_⟩
    rw [he]
  have hagree : ∀ c ≤ a, p i (2*m-c) = p j (2*m-c) := by
    intro c hca
    exact hc (T-(2*m-c)) (by dsimp [a,l,T] at *; omega)
  have hne : p i (2*m-(a+1)) ≠ p j (2*m-(a+1)) := by
    dsimp only [p,forwardTrace]
    rw [show T - (2*m-(a+1)) = l+1 by dsimp [a,l,T]; omega,
      backTrace_succ_last,backTrace_succ_last,← hc l le_rfl,hx,
      show (T:ℤ)-(l:ℤ)-1 = (t:ℤ)-1 by omega]
    exact hb
  have H := shared_suffix_split_mem (S.image fun q => reverseTrace q m (2*m))
    (2*m-m) a ha (reverseTrace (p i) m (2*m)) (reverseTrace (p j) m (2*m))
    (Finset.mem_image_of_mem _ (hmem i hi)) (Finset.mem_image_of_mem _ (hmem j hj))
    (reverseTrace_take_agree _ _ m (2*m) a ha.le hagree)
    (reverseTrace_take_differ _ _ m (2*m) a ha hne)
  rw [reverseTrace_last _ m (2*m) a ha.le,show 2*m-a=t by dsimp [a]; omega,hi] at H
  exact H

#print axioms visitorSplits_le
#print axioms actualBirthAt_visitorSplit
end KpzJumpAudit.FiniteLPP

