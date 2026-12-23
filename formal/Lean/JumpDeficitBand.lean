import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Find

/- A real-valued potential with one-sided increments bounded by s.
   A high terminal forces a negative segment in each disjoint potential
   band. No stochastic assumptions and no rounding of potentials. -/
namespace KpzJumpAudit

theorem real_deficit_band (D : ℕ → ℝ) (n j : ℕ) (s : ℝ)
    (hs : 0 < s) (h0 : D 0 = 0)
    (hn : (2 * (j : ℝ) + 1) * s ≤ D n)
    (hstep : ∀ i < n, D (i+1) ≤ D i + s) :
    ∃ l m : ℕ, l < m ∧ m ≤ n ∧ D l ≤ (2 * (j:ℝ)) * s ∧
      (2 * (j:ℝ) + 1) * s ≤ D m ∧
      (∀ k, l < k → k ≤ m →
        (2 * (j:ℝ)) * s < D k ∧ D k ≤ (2 * (j:ℝ) + 2) * s) ∧
      D l - D m ≤ -s := by
  classical
  let a := (2 * (j : ℝ)) * s
  have ha : 0 ≤ a := by unfold a; positivity
  have hterminal : a + s ≤ D n := by linarith only [hn,show (2 * (j:ℝ)+1)*s = a+s by unfold a; ring]
  let m := Nat.find (show ∃ k, a+s ≤ D k from ⟨n,hterminal⟩)
  have hm : a+s ≤ D m := Nat.find_spec (show ∃ k, a+s ≤ D k from ⟨n,hterminal⟩)
  have hmn : m ≤ n := Nat.find_min' _ hterminal
  have hmfirst (i : ℕ) (hi : i < m) : D i < a+s :=
    lt_of_not_ge (Nat.find_min _ hi)
  have hmpos : 0 < m := by
    by_contra! hh
    have hmzero : m = 0 := Nat.eq_zero_of_le_zero hh
    rw [hmzero,h0] at hm
    linarith
  have hmupper : D m ≤ a+s+s := by
    have hprev : m-1 < m := by omega
    have hnext : m-1+1 = m := by omega
    have ht := hstep (m-1) (lt_of_lt_of_le hprev hmn)
    rw [hnext] at ht
    linarith [hmfirst (m-1) hprev]
  let candidates := (Finset.range m).filter fun i => D i ≤ a
  have hmem0 : 0 ∈ candidates := by simp [candidates,hmpos,h0,ha]
  let l := candidates.max' ⟨0,hmem0⟩
  have hlmem : l ∈ candidates := Finset.max'_mem _ _
  have hl : l < m ∧ D l ≤ a := by simpa [candidates] using hlmem
  have hlow (k : ℕ) (hk : l < k) (hkm : k ≤ m) : a < D k := by
    by_contra! h
    rcases lt_or_eq_of_le hkm with hlt | heq
    · have hkc : k ∈ candidates := by simp [candidates,hlt,h]
      exact (not_lt_of_ge (Finset.le_max' _ _ hkc)) hk
    · rw [heq] at h
      linarith
  have hupper (k : ℕ) (hkm : k ≤ m) : D k ≤ a+s+s := by
    rcases lt_or_eq_of_le hkm with hlt | heq
    · linarith [hmfirst k hlt]
    · simpa [heq] using hmupper
  refine ⟨l,m,hl.1,hmn,hl.2,?_,?_,by linarith [hl.2,hm]⟩
  · linarith only [hm,show (2 * (j:ℝ)+1)*s = a+s by unfold a; ring]
  · intro k hkl hkm
    exact ⟨hlow k hkl hkm,by linarith only [hupper k hkm,show (2 * (j:ℝ)+2)*s = a+s+s by unfold a; ring]⟩

theorem real_deficit_bands_disjoint (s : ℝ) (hs : 0 < s) {j k : ℕ} (hjk : j < k) :
    Disjoint {x : ℝ | (2*(j:ℝ))*s < x ∧ x ≤ (2*(j:ℝ)+2)*s}
      {x : ℝ | (2*(k:ℝ))*s < x ∧ x ≤ (2*(k:ℝ)+2)*s} := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hjk
  have h' : (2*(j:ℝ)+2)*s ≤ (2*(k:ℝ))*s :=
    mul_le_mul_of_nonneg_right (by linarith) hs.le
  exact (not_lt_of_ge (hx.2.trans h')) hy.1

#print axioms real_deficit_band
#print axioms real_deficit_bands_disjoint
end KpzJumpAudit
