import JumpBirthVisitorSplit
import JumpBirthBox
import JumpBirthLocal

set_option maxHeartbeats 1800000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {ι J : Type*} {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j))
  [Fintype J] (lo hi : J → ι)

theorem birthAt_cell_unique (hord : ∀ j, slope (lo j) ≤ slope (hi j))
    (hdis : ∀ i j, i ≠ j → slope (hi i) ≤ slope (lo j) ∨ slope (hi j) ≤ slope (lo i))
    (k : ℕ) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ i j, ∀ t x : ℤ,
      ω ∈ actualBirthAt (f (lo i)).B (f (hi i)).B k t x →
      ω ∈ actualBirthAt (f (lo j)).B (f (hi j)).B k t x → i = j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases he : i = j
  · exact Filter.Eventually.of_forall (fun _ _ _ _ _ => he)
  have ho (p q : J) (hpq : slope (hi p) ≤ slope (lo q)) :=
    ordered_tilt_births_disjoint _ _ _ _ (hord p) hpq (hord q)
      _ _ _ _ (f (lo p)).buse (f (hi p)).buse (f (lo q)).buse (f (hi q)).buse
  rcases hdis i j he with h|h
  · filter_upwards [ho i j h] with ω hh t x hp hq
    obtain ⟨_,_,_,hb⟩ := (actualBirthAt_trace _ _ k t x ω).mp hp
    obtain ⟨_,_,_,hc⟩ := (actualBirthAt_trace _ _ k t x ω).mp hq
    exact (hh t x ⟨hb,hc⟩).elim
  · filter_upwards [ho j i h] with ω hh t x hp hq
    obtain ⟨_,_,_,hb⟩ := (actualBirthAt_trace _ _ k t x ω).mp hp
    obtain ⟨_,_,_,hc⟩ := (actualBirthAt_trace _ _ k t x ω).mp hq
    exact (hh t x ⟨hc,hb⟩).elim

/-- Each time-space point contributes at most once across the entire mesh.
The map retains both the depth of the split and its exact horizontal coordinate. -/
theorem birthBox_count_le_visitorMiddle (hord : ∀ j, slope (lo j) ≤ slope (hi j))
    (hdis : ∀ i j, i ≠ j → slope (hi i) ≤ slope (lo j) ∨ slope (hi j) ≤ slope (lo i))
    (m k W : ℕ) (hkm : 2*m ≤ k) (v L : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights,
      (∑ i, ∑ z ∈ birthBox m W v L,
          (actualBirthAt (f (lo i)).B (f (hi i)).B k z.1 z.2).indicator (fun _ => (1:ℝ)) ω) ≤
        (visitorMiddle slope f (3*m) m (2*m) v L (L+W) ω : ℝ) := by
  filter_upwards [birthAt_cell_unique slope f lo hi hord hdis k] with ω hu
  let B := birthBox m W v L
  let P := (Finset.univ : Finset J) ×ˢ B
  let E := fun p : J × (ℤ × ℤ) =>
    actualBirthAt (f (lo p.1)).B (f (hi p.1)).B k p.2.1 p.2.2
  let A := P.filter (fun p => ω ∈ E p)
  let g := fun p : J × (ℤ × ℤ) => (2*m-p.2.1.toNat,p.2.2)
  have hh {i : J} {z : ℤ × ℤ} (hp : (i,z) ∈ A) :
      z ∈ birthBox m W v L ∧ ω ∈ actualBirthAt (f (lo i)).B (f (hi i)).B k z.1 z.2 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_product.mp h₁).2,h₂⟩
  have hmap : ∀ p ∈ A, g p ∈ visitorSplits slope f m v L (L+W) ω := by
    rintro ⟨i,t,x⟩ hp
    obtain ⟨hz,he⟩ := hh hp
    obtain ⟨ht,ht',hx,hx'⟩ := birthBox_mem hz
    dsimp only at ht ht' hx hx' he
    have heq : (t.toNat:ℤ) = t := by omega
    apply actualBirthAt_visitorSplit slope f (lo i) (hi i) m k t.toNat hkm
      (by omega) (by omega) x v L (L+W) hv _ ω
    · rwa [heq]
    · have hcast : (t.toNat : ℝ) = (t:ℝ) := by exact_mod_cast heq
      rw [hcast]
      exact ⟨hx,hx'.le⟩
  have hinj : ∀ p ∈ A, ∀ q ∈ A, g p = g q → p = q := by
    rintro ⟨i,t,x⟩ hp ⟨j,s,y⟩ hq he
    obtain ⟨hz,hp'⟩ := hh hp
    obtain ⟨hw,hq'⟩ := hh hq
    obtain ⟨ht,ht',_⟩ := birthBox_mem hz
    obtain ⟨hs,hs',_⟩ := birthBox_mem hw
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    dsimp only [g] at ht ht' hs hs' h₁ h₂ hp' hq'
    have hts : t = s := by omega
    subst s
    subst y
    exact Prod.ext (hu i j t x hp' hq') rfl
  have hc := (Finset.card_le_card_of_injOn g hmap hinj).trans
    (visitorSplits_le slope f m v L (L+W) ω)
  calc
    _ = ∑ p ∈ P, (E p).indicator (fun _ => (1:ℝ)) ω := by
      unfold P
      rw [Finset.sum_product]
    _ = (A.card : ℝ) := by
      simp [A, Set.indicator]
    _ ≤ _ := by exact_mod_cast hc

theorem visitorMiddle_integrable [Countable ι] (T a b : ℕ) (v L U : ℝ) :
    Integrable (fun ω => (visitorMiddle slope f T a b v L U ω : ℝ))
      (LPP.iid LPP.uniformWeights) := by
  let F := visitorCandidates T L U
  refine Integrable.mono' (integrable_const (F.card:ℝ))
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      (visitorMiddle_measurable slope f T a b v L U)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h : visitorMiddle slope f T a b v L U ω ≤ F.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  exact_mod_cast h

/-- Local intensity inequality in the original iid Uniform environment.
Taking expectations gives the factor mW without a union bound over cells. -/
theorem birthBox_rate_le_visitorMiddle [Countable ι]
    (hord : ∀ j, slope (lo j) ≤ slope (hi j))
    (hdis : ∀ i j, i ≠ j → slope (hi i) ≤ slope (lo j) ∨ slope (hi j) ≤ slope (lo i))
    (m k W : ℕ) (hkm : 2*m ≤ k) (v L : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) :
    (m:ℝ)*W * (∑ j, (LPP.iid LPP.uniformWeights).real
      (actualBirthSurvival (f (lo j)).B (f (hi j)).B k)) ≤
      ∫ ω, (visitorMiddle slope f (3*m) m (2*m) v L (L+W) ω : ℝ)
        ∂LPP.iid LPP.uniformWeights := by
  let μ := LPP.iid LPP.uniformWeights
  let S := birthBox m W v L
  let g := fun j (ω : Environment) =>
    ∑ z ∈ S, (actualBirthAt (f (lo j)).B (f (hi j)).B k z.1 z.2).indicator
      (fun _ => (1:ℝ)) ω
  have hi' (j : J) : Integrable (g j) μ := by
    apply integrable_finsetSum
    intro z _
    exact (integrable_const 1).indicator (actualBirthAt_measurable _ _
      (f (lo j)).rep.1 (f (hi j)).rep.1 k _ _)
  have he (j : J) : (∫ ω, g j ω ∂μ) = (m:ℝ)*W *
      μ.real (actualBirthSurvival (f (lo j)).B (f (hi j)).B k) := by
    have h := birthAt_expected_count (uniform_contact_interior (slope (lo j)))
      (uniform_contact_interior (slope (hi j))) (f (lo j)).buse (f (hi j)).buse
      (f (lo j)).rep.1 (f (hi j)).rep.1 k (birthBox m W v L)
    rw [birthBox_card,Nat.cast_mul] at h
    exact h
  have H := integral_mono_ae (integrable_finsetSum Finset.univ (fun j _ => hi' j))
    (visitorMiddle_integrable slope f (3*m) m (2*m) v L (L+W))
    (birthBox_count_le_visitorMiddle slope f lo hi hord hdis m k W hkm v L hv)
  rw [integral_finsetSum _ (fun j _ => hi' j)] at H
  rw [Finset.mul_sum]
  exact le_trans (le_of_eq (Finset.sum_congr rfl (fun j _ => (he j).symm))) H

#print axioms birthAt_cell_unique
#print axioms birthBox_count_le_visitorMiddle
#print axioms visitorMiddle_integrable
#print axioms birthBox_rate_le_visitorMiddle
end KpzJumpAudit.FiniteLPP

