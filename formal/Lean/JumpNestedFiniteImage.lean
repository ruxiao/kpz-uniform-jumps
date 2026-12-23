import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic

noncomputable section
open Classical Set Filter Topology
namespace KpzJumpAudit

/-- Bounded cardinality along a nested sequence of finite value sets
forces eventual stabilization. In particular, the union has the same
bound, and taking right limits cannot create new real values. -/
theorem nested_bounded_sets_stabilize {α : Type*} (V : ℕ→Set α)
    (hmono : Monotone V) (K : ℕ) (hK : ∀ n,(V n).encard≤ K) :
    ∃ N,∀ n,N≤ n→V n=V N := by
  have hfin (n : ℕ) := finite_of_encard_le_coe (hK n)
  have hcard (n : ℕ) : (V n).ncard≤ K := (encard_le_coe_iff_finite_ncard_le.mp (hK n)).2
  let P : ℕ→Prop := fun k=>∃ n,(V n).ncard=k
  have hP : P ((V 0).ncard) := ⟨0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.findGreatest_spec (P:=P) (hcard 0) hP
  refine ⟨N,fun n hn=>?_⟩
  have hle : (V n).ncard≤(V N).ncard := by
    rw [hN]
    exact Nat.le_findGreatest (P:=P) (hcard n) ⟨n,rfl⟩
  have hEnc : (V n).encard≤(V N).encard := by
    rw [←(hfin n).cast_ncard_eq,←(hfin N).cast_ncard_eq]
    exact_mod_cast hle
  exact ((hfin N).eq_of_subset_of_encard_le (hmono hn) hEnc).symm

theorem nested_bounded_union {α : Type*} (V : ℕ→Set α)
    (hmono : Monotone V) (K : ℕ) (hK : ∀ n,(V n).encard≤ K) :
    (⋃ n,V n).encard≤ K := by
  obtain ⟨N,hN⟩ := nested_bounded_sets_stabilize V hmono K hK
  have heq : (⋃ n,V n)=V N := by
    refine Subset.antisymm ?_ (subset_iUnion V N)
    apply iUnion_subset
    intro n
    by_cases hn : N≤ n
    · rw [hN n hn]
    · exact hmono (by omega)
  rw [heq]
  exact hK N

theorem nested_bounded_right_limits (V : ℕ→Set ℝ) (hmono : Monotone V) (K : ℕ)
    (hK : ∀ n,(V n).encard≤ K) {ι : Type*} (l : Filter ι) [l.NeBot]
    (g : ι→ℝ) (x : ℝ) (hg : ∀ᶠ i in l,g i∈⋃ n,V n)
    (hx : Tendsto g l (𝓝 x)) :
    x∈⋃ n,V n := by
  have hfin : (⋃ n,V n).Finite := finite_of_encard_le_coe (nested_bounded_union V hmono K hK)
  exact hfin.isClosed.mem_of_tendsto hx hg

#print axioms nested_bounded_sets_stabilize
#print axioms nested_bounded_union
#print axioms nested_bounded_right_limits
end KpzJumpAudit
