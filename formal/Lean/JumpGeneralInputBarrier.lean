import JumpDirectionalBarrier

noncomputable section
open MeasureTheory Set Real LPP.Directional
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {Ω : Type*} [MeasurableSpace Ω]

def generalInputBarrier (X : ℤ→Ω→ℝ) (i : ℤ) (w : ℕ) (A ε z : ℝ) : Set Ω :=
  {ω | ∃ j : ℤ,z < |X j ω-X i ω|/A-ε*|(j:ℝ)-i|/w}

theorem generalInputBarrier_measurable (X : ℤ→Ω→ℝ) (hX : ∀ j,Measurable (X j))
    (i : ℤ) (w : ℕ) (A ε z : ℝ) : MeasurableSet (generalInputBarrier X i w A ε z) := by
  simp only [generalInputBarrier,ofPred_exists]
  exact MeasurableSet.iUnion fun j=>measurableSet_lt measurable_const
    (((continuous_abs.measurable.comp ((hX j).sub (hX i))).div_const _).sub measurable_const)

/-- (11.1) alone yields the general-input barrier used for (17.1).
The previously verified maximal inequality and barrier shell bound
apply to arbitrary input dependence; stationarity is unnecessary. -/
theorem general_input_barrier_of_moments (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (X : ℤ→Ω→ℝ) (B D ε : ℝ) (hB : 0<B) (hD : 0<D) (hε : 0<ε)
    (h : ∀ r : ℝ,1≤r→∀ (i : ℤ) (k : ℕ),0<k →
      eLpNorm (X (i+k)-X i) (ENNReal.ofReal r) ρ≤ENNReal.ofReal (B*r*√(k:ℝ))) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ (i : ℤ) (w : ℕ) (A z : ℝ),
      0<w → √(w:ℝ)≤D*A → 1≤z →
      ρ.real (generalInputBarrier X i w A ε z)≤C*exp (-c*√z) := by
  let B' := 128*B
  let c := exp (-1)*min 1 ε/(4*B'*D)
  have hc : 0<c := by unfold c B';positivity
  have hcsmall : 4*(B'*D)*c≤exp (-1)*min 1 ε := by
    unfold c
    have he : 4*B'*D≠0 := by unfold B';positivity
    have hB0 : B'≠0 := by unfold B';positivity
    field_simp [hB0] <;> norm_num
  let C := exp 1/(1-exp (-c))
  have hC : 0<C := div_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hc)))
  refine ⟨c,C,hc,hC,?_⟩
  intro i w A z hw hA hz
  let Y := fun j : ℤ => X (i+j)
  have hm (r : ℝ) (hr : 1≤r) (n : ℕ) :
      eLpNorm (maximal Y n) (ENNReal.ofReal r) ρ≤ENNReal.ofReal (B'*r*√(n:ℝ)) := by
    apply maximal_moment hB.le _ hr
    intro r hr j k hk
    have h' := h r hr (i+j) k hk
    simpa [Y,add_assoc] using h'
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hDA : 0<D*A := (sqrt_pos.mpr hw').trans_le hA
  have ha : 0<A := pos_of_mul_pos_right hDA hD.le
  let E (n : ℕ) := {ω | (z+ε*(n:ℝ)^2)*A < maximal Y ((n+1)^2*w) ω}
  refine barrier_sum hc E ?_ (fun n => probability_le_of_eLpNorm (by positivity) ?_)
  · rintro ω ⟨j,hj⟩
    obtain ⟨n,hn,hr⟩ := barrier_shell_index hw j i
    have he : |X j ω-X i ω|≤maximal Y ((n+1)^2*w) ω := by
      have h' := le_maximal Y (k:=((n+1)^2*w)) (i:=j-i) hr ω
      simpa [Y] using h'
    refine mem_iUnion.mpr ⟨n,lt_of_lt_of_le ?_ he⟩
    change (z+ε*(n:ℝ)^2)*A < |X j ω-X i ω|
    rw [←lt_div_iff₀ ha]
    rw [mul_div_assoc] at hj
    linarith only [hj,mul_le_mul_of_nonneg_left hn hε.le]
  · intro hr
    refine (hm _ hr _).trans (ENNReal.ofReal_le_ofReal ?_)
    have H := barrier_moment_order hA hcsmall hε hz n
    have H' : D*(B'*(c*(√z+n))*√(↑((n+1)^2*w : ℕ):ℝ)) ≤
      D*(exp (-1)*((z+ε*(n:ℝ)^2)*A)) := by
      convert H using 1 <;> ring
    by_contra! hh
    have hh' := mul_lt_mul_of_pos_left hh hD
    linarith only [H',hh']

#print axioms general_input_barrier_of_moments
end KpzJumpAudit.FiniteLPP
