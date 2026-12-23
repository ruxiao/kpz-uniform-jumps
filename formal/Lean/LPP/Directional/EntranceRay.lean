module

public import LPP.Directional.EntranceBasic

/-!
# Finite first entrance of a recovering ray, p. 48

Any subsequential limiting direction with positive vertical component forces
the ray above each fixed level. The tie rule and the first hitting time are
measurable on the full state space, including exceptional configurations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Directional

open Stationary LowerTail

variable {s : State} {m i : ℤ}

theorem measurable_nextSite (x : Site) : Measurable fun s => nextSite s x := by
  unfold nextSite
  have h (y : Site) : Measurable fun s => increment s x y := by
    unfold increment height
    fun_prop
  exact Measurable.ite (measurableSet_le (h _) (h _)) measurable_const measurable_const

theorem measurable_ray (x : Site) (n : ℕ) : Measurable fun s => ray s x n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hn : Measurable (fun z : State × Site => nextSite z.1 z.2) :=
      measurable_from_prod_countable_left measurable_nextSite
    simp only [ray, Function.iterate_succ_apply']
    exact hn.comp (measurable_id.prodMk ih)

theorem measurable_entryTime (m i : ℤ) : Measurable (entryTime m i) := by
  unfold entryTime
  apply measurable_firstWitness
  intro n
  exact measurableSet_le measurable_const (measurable_ray (i,0) n).snd

theorem measurable_entryColumn (m i : ℤ) : Measurable (entryColumn m i) := by
  have hr : Measurable (fun z : State × ℕ => ray z.1 (i,0) z.2) :=
    measurable_from_prod_countable_left (measurable_ray (i,0))
  exact (hr.comp (measurable_id.prodMk (measurable_entryTime m i))).fst

theorem entryColumn_ge (m i : ℤ) (s : State) : i ≤ entryColumn m i s := by
  have hr (n : ℕ) : i ≤ (ray s (i,0) n).1 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (ray_step s (i,0) n).le.1
  exact hr _

/-- The argument applies to any path with a nonhorizontal accumulation
direction, with no uniqueness or convergence of directions required. -/
theorem reaches_row {γ : ℕ → Site} {z : ℝ × ℝ}
    (hz : AccumulationDirection γ z) (hp : 0 < z.2) (m : ℤ) :
    ∃ n, m ≤ (γ n).2 := by
  obtain ⟨φ, hφ, ht⟩ := hz
  by_contra! hb
  have hlim : Tendsto (fun n => ((m - (γ 0).2 : ℤ) : ℝ) / φ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  apply hp.not_ge
  refine le_of_tendsto_of_tendsto' ht.snd_nhds hlim fun n => ?_
  exact div_le_div_of_nonneg_right
    (Int.cast_le.mpr (sub_le_sub (hb (φ n)).le le_rfl)) (Nat.cast_nonneg _)

theorem recovering_reaches_row (hu : ∀ v, Update v s)
    (hd : ∀ γ, RecoveringPath s γ → ∀ z, AccumulationDirection γ z → 0 < z.2)
    (m i : ℤ) : ∃ n, m ≤ (ray s (i,0) n).2 := by
  have hγ := recovering_ray hu (i,0)
  obtain ⟨z, hz⟩ := hγ.exists_direction
  exact reaches_row hz (hd _ hγ z hz) m

/-- The first entrance uses a vertical edge. The preceding vertex is the
terminal vertex for the row score, with the same column as the entrance. -/
theorem entry_last_step (hm : 0 < m) (h : ∃ n, m ≤ (ray s (i,0) n).2) :
    ∃ n : ℕ, entryTime m i s = n+1 ∧
      ray s (i,0) n = (entryColumn m i s, m-1) ∧
      ray s (i,0) (n+1) = (entryColumn m i s, m) ∧
      ∀ k : ℕ, k < n+1 → (ray s (i,0) k).2 < m := by
  have ht : m ≤ (ray s (i,0) (entryTime m i s)).2 := firstWitness_spec h
  have he : (ray s (i,0) (entryTime m i s)).1 = entryColumn m i s := rfl
  have hlt (k : ℕ) (hk : k < entryTime m i s) : (ray s (i,0) k).2 < m :=
    lt_of_not_ge fun h' => hk.not_ge
      (firstWitness_le (P := fun n => m ≤ (ray s (i,0) n).2) h')
  cases hτ : entryTime m i s with
  | zero =>
    rw [hτ] at ht
    exact False.elim (hm.not_ge ht)
  | succ n =>
    rw [hτ] at ht he hlt
    have hn := hlt n (Nat.lt_succ_self _)
    have hnext := ray_step s (i,0) n
    have hv : ray s (i,0) (n+1) = north (ray s (i,0) n) := by
      rcases hnext with hu | hu
      · rw [hu] at ht
        exact False.elim (hn.not_ge ht)
      exact hu
    rw [hv] at ht he
    change m ≤ (ray s (i,0) n).2 + 1 at ht
    have hp : ray s (i,0) n = (entryColumn m i s, m-1) :=
      Prod.ext he (by dsimp; omega)
    exact ⟨n, rfl, hp, by rw [hv, hp]; simp [north], hlt⟩

end LPP.Directional
