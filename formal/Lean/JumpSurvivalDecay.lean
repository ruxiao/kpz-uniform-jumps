import JumpActualSeparationIdentity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Filter Topology
namespace KpzJumpAudit

/-- The already established variance/width lower bound suffices for
vanishing survival; no identification of the KPZ exponents is needed. -/
theorem survival_decay (W R : ℕ→ℝ) (C K : ℝ) (hC : 0<C) (hK : 0<K)
    (h : ∀ n : ℕ,0<n→0<W n ∧ 0≤R n ∧ (n:ℝ)≤C*(W n)^2 ∧ W n*R n≤K) :
    Tendsto R atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : ∀ᶠ n : ℕ in atTop,C*K^2/ε^2<(n:ℝ) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop _)
  filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with n hn hn'
  obtain ⟨hw,hr,hN,hWR⟩ := h n hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hr]
  by_contra! H
  have hwe : W n*ε≤K := (mul_le_mul_of_nonneg_left H hw.le).trans hWR
  have hsq : (W n*ε)^2≤K^2 := sq_le_sq' (by have := mul_nonneg hw.le hε.le;linarith) hwe
  have hn'' : C*K^2<(n:ℝ)*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn
  have hN' := mul_le_mul_of_nonneg_right hN (sq_nonneg ε)
  have hsq' := mul_le_mul_of_nonneg_left hsq hC.le
  nlinarith

#print axioms survival_decay
end KpzJumpAudit
