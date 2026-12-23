import JumpMiddlePackingCount
import JumpCommonRowsMeeting
import JumpActualTiltFamily
import JumpActualPairLabels
import Mathlib.Data.Fintype.Pi

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem backTrace_measurable {Ω : Type*} [MeasurableSpace Ω] (F : Ω → ℤ → Row)
    (hm : ∀ t x, Measurable (fun ω => F ω t x)) (k : ℕ) (t x : ℤ) :
    Measurable (fun ω => backTrace (F ω) k t x) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [backTrace_succ_last]
    exact measurable_int_select _ (rowParent_measurable_family F hm _) _ ih

theorem backTrace_range (F : ℤ → Row) (k : ℕ) (t x : ℤ) :
    backTrace F k t x ≤ x ∧ x ≤ backTrace F k t x + k := by
  induction k with
  | zero => simp [backTrace]
  | succ k ih =>
    rw [backTrace_succ_last]
    unfold rowParent
    split <;> omega

def traceVisits (T : ℕ) (v L U : ℝ) (p : ℕ → ℤ) : Prop :=
  ∃ t ≤ T, L ≤ (p t : ℝ) - v*t ∧ (p t : ℝ) - v*t ≤ U

def visitorCandidates (T : ℕ) (L U : ℝ) : Finset (ℕ → ℤ) :=
  (Fintype.piFinset (fun _ : Fin (T+1) =>
    Finset.Icc (⌊L⌋ - (T:ℤ)) (⌈U⌉ + 2*(T:ℤ)))).image
      (fun p t => p ⟨min t T,by omega⟩)

/-- The finite set contains every visiting path, with no probabilistic
cutoff on the terminal and no bound on the number of slopes. -/
theorem forwardTrace_mem_candidates (T : ℕ) (v L U : ℝ) (hv : 0 ≤ v ∧ v ≤ 1)
    (F : ℤ → Row) (x : ℤ) (h : traceVisits T v L U (forwardTrace F T x)) :
    forwardTrace F T x ∈ visitorCandidates T L U := by
  obtain ⟨k,hk,hlo,hhi⟩ := h
  let p := forwardTrace F T x
  have hl : ⌊L⌋ ≤ p k := by
    have h₁ : ((⌊L⌋:ℤ) : ℝ) ≤ (p k : ℝ) := by
      change L ≤ (p k : ℝ) - v*k at hlo
      linarith [Int.floor_le L,mul_nonneg hv.1 (Nat.cast_nonneg (α := ℝ) k)]
    exact_mod_cast h₁
  have hu : p k ≤ ⌈U⌉ + (T:ℤ) := by
    have h₁ : (p k : ℝ) ≤ ((⌈U⌉:ℤ) : ℝ) + (T:ℝ) := by
      change (p k : ℝ) - v*k ≤ U at hhi
      linarith [Int.le_ceil U,mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) k) hv.2,
        (show (k:ℝ) ≤ T by exact_mod_cast hk)]
    exact_mod_cast h₁
  have bounds (t : ℕ) : p t ≤ x ∧ x ≤ p t + (T:ℤ) := by
    have H := backTrace_range F (T-t) (T:ℤ) x
    dsimp only [p,forwardTrace]
    omega
  refine Finset.mem_image.mpr ⟨fun j : Fin (T+1) => p j.val,Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro j
    apply Finset.mem_Icc.mpr
    have h₁ := bounds j.val
    have h₂ := bounds k
    omega
  · funext t
    change p (min t T) = p t
    dsimp only [p,forwardTrace]
    rw [show T - min t T = T - t by omega]

variable {ι : Type*} {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j))

def visitorEvent (T : ℕ) (v L U : ℝ) (p : ℕ → ℤ) : Set Environment :=
  {ω | traceVisits T v L U p ∧
    ∃ j, p = forwardTrace (fun q => (f j).profile q ω) T (p T)}

theorem visitorEvent_measurable [Countable ι] (T : ℕ) (v L U : ℝ) (p : ℕ → ℤ) :
    MeasurableSet (visitorEvent slope f T v L U p) := by
  by_cases h : traceVisits T v L U p
  · have he : visitorEvent slope f T v L U p =
        ⋃ j, ⋂ k : ℕ, {ω | p k = forwardTrace (fun q => (f j).profile q ω) T (p T) k} := by
      ext ω
      simp only [visitorEvent,mem_ofPred_eq,h,true_and,mem_iUnion,mem_iInter]
      exact exists_congr (fun _ => funext_iff)
    rw [he]
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iInter
    intro k
    refine measurableSet_eq_fun measurable_const (backTrace_measurable
      (fun ω q => (f j).profile q ω) ?_ (T-k) T (p T))
    intro q x
    exact (measurable_pi_apply x).comp
      ((measurable_H q).comp (actualTiltState_measurable (f j).B (f j).rep.1))
  · simp [visitorEvent,h]

def visitorMiddle (T a b : ℕ) (v L U : ℝ) : Environment → ℕ :=
  middleCount (visitorCandidates T L U) (visitorEvent slope f T v L U) a b

def visitorOuter (T a b : ℕ) (v L U : ℝ) : Environment → ℕ :=
  packingMax (visitorCandidates T L U) (visitorEvent slope f T v L U)
    (fun p q => slabDisjoint p q a b)

theorem visitorMiddle_measurable [Countable ι] (T a b : ℕ) (v L U : ℝ) :
    Measurable (visitorMiddle slope f T a b v L U) :=
  middleCount_measurable _ _ (visitorEvent_measurable slope f T v L U) _ _

theorem visitorOuter_measurable [Countable ι] (T a b : ℕ) (v L U : ℝ) :
    Measurable (visitorOuter slope f T a b v L U) :=
  packingMax_measurable _ _ (visitorEvent_measurable slope f T v L U) _

/-- Simultaneously over each countable family of tilts in the original
Uniform environment, the two outer maxima control the middle count. -/
theorem visitorMiddle_le_product [Countable ι] (T a b : ℕ) (hab : a ≤ b) (hb : b ≤ T)
    (v L U : ℝ) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, visitorMiddle slope f T a b v L U ω ≤
      visitorOuter slope f T 0 a v L U ω * visitorOuter slope f T b T v L U ω := by
  have hupdate : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ j t,
      (f j).profile t ω = update (fun x => ω (-(LPP.site x t))) ((f j).profile (t-1) ω) := by
    rw [ae_all_iff]
    exact fun j => actualTiltState_update (f j).law (f j).rep
  filter_upwards [hupdate] with ω hω
  apply middleCount_le_product _ _ a b T hab hb ω
  · intro p hp
    obtain ⟨j,he⟩ := (Finset.mem_filter.mp hp).2.2
    rw [he]
    exact forwardTrace_step _ _ _
  · intro p hp q hq i j hi hj hjT hei hej t ht ht'
    obtain ⟨r,hr⟩ := (Finset.mem_filter.mp hp).2.2
    obtain ⟨s,hs⟩ := (Finset.mem_filter.mp hq).2.2
    let F := fun c : ι => fun k : ℕ => (f c).profile (k:ℤ) ω
    let w := fun k : ℕ => fun x => ω (-(LPP.site x ((k:ℤ)+1)))
    have hu (c : ι) (k : ℕ) (_ : k < T) : F c (k+1) = update (w k) (F c k) := by
      simpa only [F,w,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hω c ((k:ℤ)+1)
    have hr' : followsRows (F r) T p := by
      rw [hr]
      exact forwardTrace_follows _ _ _
    have hs' : followsRows (F s) T q := by
      rw [hs]
      exact forwardTrace_follows _ _ _
    exact commonRows_agree (F r) (F s) w p q T (hu r) (hu s) hr' hs'
      i j (by omega) hjT hei hej t (by omega) (by omega)

#print axioms forwardTrace_mem_candidates
#print axioms visitorMiddle_measurable
#print axioms visitorOuter_measurable
#print axioms visitorMiddle_le_product
end KpzJumpAudit.FiniteLPP

