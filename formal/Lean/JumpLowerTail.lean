import JumpBadSegments
import JumpDeficitBand

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit
open LPP.Disjoint
variable {ι P : Type*} [Fintype ι] [Fintype P]

/-- The sites with potentials in the jth half-open band. -/
def deficitBand (D : ι → ℝ) (s : ℝ) (j : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => (2*(j:ℝ))*s < D i ∧ D i ≤ (2*(j:ℝ)+2)*s

theorem deficitBand_disjoint (D : ι → ℝ) (s : ℝ) (hs : 0 < s) {j k : ℕ} (hjk : j < k) :
    Disjoint (deficitBand D s j) (deficitBand D s k) := by
  classical
  rw [Finset.disjoint_left]
  intro i hi hj
  have h := real_deficit_bands_disjoint s hs hjk
  rw [Set.disjoint_left] at h
  exact h (show D i ∈ {x : ℝ | (2*(j:ℝ))*s < x ∧ x ≤ (2*(j:ℝ)+2)*s} from
      (Finset.mem_filter.mp hi).2)
    (show D i ∈ {x : ℝ | (2*(k:ℝ))*s < x ∧ x ≤ (2*(k:ℝ)+2)*s} from
      (Finset.mem_filter.mp hj).2)

/-- The LPP deterministic input is precisely the potential bound on
every subsegment, and no probabilistic estimate is assumed. The score
offset is the centering plane plus the target negative score -s. -/
theorem potential_certifies_bad_segments [DecidableEq ι]
    (segs : P → Finset (Finset ι)) (offset : P → Finset ι → ℝ)
    (path : P → ℕ → ι) (n k : ℕ) (s : ℝ) (hs : 0 < s)
    (x : ι → ℝᵒᵈ) (D : ι → ℝ)
    (h0 : ∀ p, D (path p 0) = 0)
    (hn : ∀ p, (2*(k:ℝ))*s ≤ D (path p n))
    (hstep : ∀ p i, i < n → D (path p (i+1)) ≤ D (path p i) + s)
    (hsegment : ∀ p l m, l < m → m ≤ n → ∃ t ∈ segs p,
      (∀ i ∈ t, ∃ r, l < r ∧ r ≤ m ∧ i = path p r) ∧
      (∑ i ∈ t, OrderDual.ofDual (x i)) - offset p t - s ≤
        D (path p l) - D (path p m)) :
    x ∈ multiBox (List.replicate k (badSegments segs offset)) := by
  classical
  let bands := (List.range k).map (deficitBand D s)
  have hlen : bands.length = k := by simp [bands]
  have hdis : bands.Pairwise Disjoint := by
    unfold bands
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n := k)).imp fun hjk => deficitBand_disjoint D s hs hjk
  have hw : ∀ b ∈ bands, Witness (badSegments segs offset) x b := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have hjk : j < k := List.mem_range.mp hj
    refine band_witness_real segs offset x (deficitBand D s j) fun p => ?_
    have hrd : (2*(j:ℝ)+1)*s ≤ D (path p n) := by
      have hc : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hjk
      exact (mul_le_mul_of_nonneg_right (by linarith) hs.le).trans (hn p)
    obtain ⟨l,m,hlm,hmn,_,_,hinside,hscore⟩ :=
      real_deficit_band (fun r => D (path p r)) n j s hs (h0 p) hrd (hstep p)
    obtain ⟨t,ht,hvis,hbound⟩ := hsegment p l m hlm hmn
    refine ⟨t,ht,?_,by linarith⟩
    intro i hi
    obtain ⟨r,hrl,hrm,rfl⟩ := hvis i hi
    simp only [deficitBand,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hinside r hrl hrm
  have H := bands_certify_repeated bands hdis hw
  rwa [hlen] at H

/-- The exponential BKR step (12.2) once the potential inequalities
are supplied, independently for each realized environment. -/
theorem potential_lower_tail_BK (μ : ι → Measure ℝᵒᵈ)
    [∀ i, IsProbabilityMeasure (μ i)] [DecidableEq ι]
    (segs : P → Finset (Finset ι)) (offset : P → Finset ι → ℝ)
    (path : P → ℕ → ι) (n k : ℕ) (s : ℝ) (hs : 0 < s) :
    (Measure.infinitePi μ).real
      {x | ∃ D : ι → ℝ,
        (∀ p, D (path p 0) = 0) ∧
        (∀ p, (2*(k:ℝ))*s ≤ D (path p n)) ∧
        (∀ p i, i < n → D (path p (i+1)) ≤ D (path p i) + s) ∧
        (∀ p l m, l < m → m ≤ n → ∃ t ∈ segs p,
          (∀ i ∈ t, ∃ r, l < r ∧ r ≤ m ∧ i = path p r) ∧
          (∑ i ∈ t, OrderDual.ofDual (x i)) - offset p t - s ≤
            D (path p l) - D (path p m))} ≤
      ((Measure.infinitePi μ).real (badSegments segs offset)) ^ k := by
  refine (measureReal_mono ?_).trans (decreasing_event_repeated_BK μ
    (badSegments_upper segs offset) (badSegments_measurable segs offset) k)
  rintro x ⟨D,h0,hn,hstep,hseg⟩
  exact potential_certifies_bad_segments segs offset path n k s hs x D h0 hn hstep hseg

#print axioms potential_lower_tail_BK
end KpzJumpAudit
