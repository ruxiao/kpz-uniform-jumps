import JumpFreeVisitedIntegral
import JumpCubicMass
import JumpFiniteRawMass

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def freeCovProduct (n : ℕ) (b d : ℝ) (ω : Site n → ℝᵒᵈ) (v : Site n) (u : ℝ) :=
  (freeScore n (Function.update ω v (OrderDual.toDual u)) b d-freeScore n ω b d)*
    (u-OrderDual.ofDual (ω v))

def freeCovReward (n : ℕ) (b d : ℝ) (ω : Site n → ℝᵒᵈ) (v : Site n) :=
  ∫ u,freeCovProduct n b d ω v u ∂LPP.uniformWeights

theorem freeCovReward_nonneg (n : ℕ) (b d : ℝ) (ω : Site n → ℝᵒᵈ) (v : Site n) :
    0≤freeCovReward n b d ω v :=
  integral_nonneg (freeScore_resample_cov_nonnegative b d ω v)

/-- On a good raw-mass event, summing single-coordinate resampling
products over any deterministic set containing the actual maximizing
path yields a linear lower bound. -/
theorem freeCovReward_mass {n : ℕ} (b d c : ℝ) (hc : 0≤c) (hn : 1≤c/2*n)
    (ω : Site n → ℝᵒᵈ) (hω : ∀ v,0≤OrderDual.ofDual (ω v) ∧ OrderDual.ofDual (ω v)≤1)
    (hraw : ω∉finiteRawBad n c)
    (y : Fin (n+1)) (p : Path n y) (hp : freeScore n ω b d=prefixScore ω b d p n)
    (B : Finset (Site n)) (hB : ∀ i<n,vertex p (i+1)∈B) :
    (c/2)^3*n/8≤∑ v ∈ B,freeCovReward n b d ω v := by
  classical
  let S := (Finset.range n).image fun i => vertex p (i+1)
  let X (i : ℕ) := 1-OrderDual.ofDual (ω (vertex p (i+1)))
  have hsum : (c/2)*((Finset.range n).card:ℝ)≤∑ i ∈ Finset.range n,X i := by
    have H : prefixScore ω 0 0 p n≤(1-c)*(n:ℝ)+1 := by
      by_contra! h
      exact hraw ⟨y,p,h⟩
    rw [prefix_plane _ _ _ _ _ le_rfl,zero_mul,zero_mul,sub_zero,sub_zero] at H
    unfold X
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range,mul_one]
    nlinarith only [H,hn]
  have hcube := KpzJumpAudit.cubic_mass_lower (Finset.range n) X (c/2) (by positivity)
    (fun i _ => sub_nonneg.mpr (hω _).2) hsum
  rw [Finset.card_range] at hcube
  apply (div_le_div_of_nonneg_right hcube (by norm_num : (0:ℝ)≤8)).trans
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ i ∈ Finset.range n,freeCovReward n b d ω (vertex p (i+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact uniform_free_visited_resampling_integral y b d ω hω p hp i (Finset.mem_range.mp hi)
    _ = ∑ v ∈ S,freeCovReward n b d ω v := by
      unfold S
      rw [Finset.sum_image]
      intro i hi j hj he
      exact arrival_vertex_inj p (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
    _ ≤ ∑ v ∈ B,freeCovReward n b d ω v := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun v _ _ => freeCovReward_nonneg n b d ω v)
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact hB i (Finset.mem_range.mp hi)

#print axioms freeCovReward_mass
end KpzJumpAudit.FiniteLPP
