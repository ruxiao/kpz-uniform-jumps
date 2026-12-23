import JumpTubeIndependent

noncomputable section
open Classical MeasureTheory ProbabilityTheory Set LPP LPP.Stationary
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {N p g : ℕ}

/-- Consecutive integer distances for a chain of p+1 angular cells. -/
def tubeGap (z : Fin (p+1) → Fin N) (j : Fin p) : ℕ :=
  (z j.succ).val - (z j.castSucc).val

def TubeSpaced (g : ℕ) (z : Fin (p+1) → Fin N) : Prop :=
  ∀ j, g ≤ tubeGap z j

theorem TubeSpaced.strictMono {z : Fin (p+1) → Fin N} (hz : TubeSpaced g z)
    (hg : 0 < g) : StrictMono z := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  have h := hz j
  unfold tubeGap at h
  exact Fin.lt_def.mpr (by omega)

/-- A chain weighted by a nonnegative kernel with bounded row sums. -/
def tubeChain {α : Type*} (k : α → α → ℝ) (z : Fin (p+1) → α) : ℝ :=
  ∏ j : Fin p, k (z j.castSucc) (z j.succ)

theorem tubeChain_nonneg {α : Type*} {k : α → α → ℝ} (hk : ∀ i j, 0 ≤ k i j)
    (z : Fin (p+1) → α) : 0 ≤ tubeChain k z :=
  Finset.prod_nonneg fun _ _ => hk _ _

theorem tubeChain_snoc {α : Type*} (k : α → α → ℝ)
    (z : Fin (p+1) → α) (y : α) :
    tubeChain k (Fin.snoc (α := fun _ => α) z y) = tubeChain k z * k (z (Fin.last p)) y := by
  unfold tubeChain
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

/-- Sum over all strings. A forbidden transition is encoded by a zero
kernel entry, so no factorial loss is needed for ordered selections. -/
theorem tubeChain_sum_le {α : Type*} [Fintype α] (k : α → α → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (T : ℝ) (hT : 0 ≤ T) (hrow : ∀ i, ∑ j, k i j ≤ T)
    (p : ℕ) :
    ∑ z : Fin (p+1) → α, tubeChain k z ≤ (Fintype.card α : ℝ) * T^p := by
  induction p with
  | zero => simp [tubeChain]
  | succ p ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (p+2) => α)), Fintype.sum_prod_type,
      Finset.sum_comm]
    calc
      _ = ∑ z : Fin (p+1) → α, ∑ y : α, tubeChain k z * k (z (Fin.last p)) y := by
        apply Finset.sum_congr rfl
        intro z _
        exact Finset.sum_congr rfl fun y _ => tubeChain_snoc k z y
      _ ≤ ∑ z : Fin (p+1) → α, tubeChain k z * T := by
        apply Finset.sum_le_sum
        intro z _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hrow _) (tubeChain_nonneg hk z)
      _ ≤ _ := by
        rw [← Finset.sum_mul, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih hT

def tubeGapKernel (g : ℕ) (K : ℝ) (x y : Fin N) : ℝ :=
  if g ≤ y.val - x.val then K / (((y.val - x.val : ℕ) : ℝ)^2) else 0

theorem tubeGapKernel_nonneg {K : ℝ} (hK : 0 ≤ K) (x y : Fin N) :
    0 ≤ tubeGapKernel g K x y := by unfold tubeGapKernel; split <;> positivity

private theorem tube_gap_step {K : ℝ} (hK : 0 ≤ K) {d : ℕ} (hd : 1 ≤ d) :
    K / ((d:ℝ)^2) ≤ -(2*K/((d:ℝ)+1)) - -(2*K/(d:ℝ)) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hd' hK]

/-- The inverse-square row sum from one occupied cell is at most 2K/g. -/
theorem tubeGapKernel_row {K : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (x : Fin N) :
    ∑ y, tubeGapKernel g K x y ≤ 2*K/g := by
  let s := Finset.univ.filter fun y : Fin N => g ≤ y.val - x.val
  let d := fun y : Fin N => y.val - x.val
  have hinj : Set.InjOn d (s : Set (Fin N)) := by
    intro y hy z hz he
    have hy' : g ≤ y.val - x.val := (Finset.mem_filter.mp hy).2
    have hz' : g ≤ z.val - x.val := (Finset.mem_filter.mp hz).2
    unfold d at he
    exact Fin.ext (by omega)
  have hsub : s.image d ⊆ Finset.Ico g (N+g) := by
    intro n hn
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hy).2, by unfold d; omega⟩
  let v := fun i : ℕ => -(2*K/(i:ℝ))
  calc
    _ = ∑ y ∈ s, K / ((d y : ℝ)^2) := by rw [Finset.sum_filter]; rfl
    _ = ∑ n ∈ s.image d, K / ((n : ℝ)^2) := (Finset.sum_image (f := fun n : ℕ => K / ((n:ℝ)^2)) hinj).symm
    _ ≤ ∑ n ∈ Finset.Ico g (N+g), K / ((n : ℝ)^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ n ∈ Finset.Ico g (N+g), (v (n+1) - v n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      simpa only [v, Nat.cast_add, Nat.cast_one] using
        tube_gap_step hK (hg.trans_le (Finset.mem_Ico.mp hn).1)
    _ ≤ _ := by
      rw [Finset.sum_Ico_sub v (Nat.le_add_left _ _)]
      unfold v
      rw [sub_neg_eq_add]
      exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))

theorem tubeGap_sum {K : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (N p : ℕ) :
    ∑ z : Fin (p+1) → Fin N, tubeChain (tubeGapKernel g K) z ≤ (N:ℝ) * (2*K/g)^p := by
  simpa only [Fintype.card_fin] using tubeChain_sum_le (tubeGapKernel g K (N := N))
    (tubeGapKernel_nonneg hK) _ (by positivity) (tubeGapKernel_row hK hg) p

#print axioms tubeChain_sum_le
#print axioms tubeGap_sum
end KpzJumpAudit.FiniteLPP
