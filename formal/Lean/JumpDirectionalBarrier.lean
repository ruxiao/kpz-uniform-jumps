import JumpStationaryMean
import LPP.Directional.Barrier

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP
open LPP.Stationary LPP.Directional LPP.Shape

/-- The same barrier in an arbitrary lattice direction, in particular
the antidiagonal direction of the input to the arrival LPP. -/
def directionalBarrierEvent (p q : ℝ) (x dir : LPP.Site) (w : ℕ) (A ε z : ℝ) : Set State :=
  {s | ∃ i : ℤ, z < |centered p q x (x+i • dir) s|/A-ε*|(i:ℝ)|/w}

theorem directionalBarrier_measurable (p q : ℝ) (x dir : LPP.Site) (w : ℕ) (A ε z : ℝ) :
    MeasurableSet (directionalBarrierEvent p q x dir w A ε z) := by
  simp only [directionalBarrierEvent,ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (((continuous_abs.measurable.comp (measurable_centered p q x (x+i • dir))).div_const _).sub measurable_const)

/-- Stretched-exponential tail for a stationary directional input on
the true width scale. No independence of increments is used. -/
theorem directional_barrier_of_moments {ν : ProbabilityMeasure State}
    (p q : ℝ) (dir : LPP.Site) (B D ε : ℝ)
    (hB : 0 < B) (hD : 0 < D) (hε : 0 < ε)
    (h : ∀ (x : LPP.Site) (r : ℝ),1 ≤ r → ∀ k : ℕ,
      eLpNorm (centeredMax p q x dir k) (ENNReal.ofReal r) (ν : Measure State) ≤
        ENNReal.ofReal (B*r*√(k:ℝ))) :
    ∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ (x : LPP.Site) (w : ℕ) (A z : ℝ),0 < w → √(w:ℝ) ≤ D*A → 1 ≤ z →
      (ν : Measure State).real (directionalBarrierEvent p q x dir w A ε z)≤C*exp (-c*√z) := by
  let c := exp (-1)*min 1 ε/(4*B*D)
  have hc : 0 < c := by unfold c;positivity
  have hcsmall : 4*(B*D)*c≤exp (-1)*min 1 ε := by
    unfold c
    have he : 4*B*D≠0 := by positivity
    field_simp <;> norm_num
  let C := exp 1/(1-exp (-c))
  have hC : 0 < C := div_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hc)))
  refine ⟨c,C,hc,hC,?_⟩
  intro x w A z hw hA hz
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hDA : 0 < D*A := (sqrt_pos.mpr hw').trans_le hA
  have ha : 0 < A := pos_of_mul_pos_right hDA hD.le
  let E (n : ℕ) := {s | (z+ε*(n:ℝ)^2)*A < centeredMax p q x dir ((n+1)^2*w) s}
  refine barrier_sum hc E ?_ (fun n => probability_le_of_eLpNorm (by positivity) ?_)
  · rintro s ⟨i,hi⟩
    obtain ⟨n,hn,hr⟩ := barrier_shell_index hw i 0
    simp only [Int.cast_zero,sub_zero] at hn hr
    refine mem_iUnion.mpr ⟨n,lt_of_lt_of_le ?_ (le_centeredMax p q x dir hr s)⟩
    change (z+ε*(n:ℝ)^2)*A < |centered p q x (x+i • dir) s|
    rw [← lt_div_iff₀ ha]
    rw [mul_div_assoc] at hi
    linarith only [hi,mul_le_mul_of_nonneg_left hn hε.le]
  · intro hr
    refine (h x _ hr _).trans (ENNReal.ofReal_le_ofReal ?_)
    have H := barrier_moment_order hA hcsmall hε hz n
    have H' : D*(B*(c*(√z+n))*√(↑((n+1)^2*w : ℕ):ℝ)) ≤
      D*(exp (-1)*((z+ε*(n:ℝ)^2)*A)) := by
      convert H using 1 <;> ring
    by_contra! hh
    have hh' := mul_lt_mul_of_pos_left hh hD
    linarith only [H',hh']

#print axioms directional_barrier_of_moments
end KpzJumpAudit.FiniteLPP
