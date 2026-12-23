module

public import LPP.Stationary.PairOutput
import Mathlib.Tactic.Linarith

/-! # Exchange of the two weights in the actual product environment, p. 33 -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace LPP.Stationary.Coupling

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r i j : ℤ} {ω : Environment}
  {p q C : ℝ} {φ : ℝ → ℝ} {s : ℕ}

def base (p q : ℝ) (ω : Environment) (m r : ℤ) :=
  bar (line p q ω (m+1)) (line p q ω m) r

theorem line_step (hm : m < 0) (ho : Optimal p q ω) :
    RowStep (line p q ω (m+1)) (fun k => ω (k,m)) (line p q ω m) :=
  ho.rowStep m hm

theorem pair_output (hm : m < 0) (ho : Optimal p q ω)
    (hc : HasCutoff (translate (0,m) ω) (segment (line p q ω m) r 0) s i)
    (d : ℝ × ℝ) :
    IsOutput (translate (0,m) ω) (coupledInput p q ω m r d) s i
      (response p q ω m r s i d) := by
  let e := ((0 : ℝ), base p q ω m r + (ω (r-1,m)+1))
  have he : coupledInput p q ω m r e = segment (line p q ω m) r 0 :=
    pair_flat (line_step hm ho) r 0
  rw [← he] at hc
  exact (hc.perturb (g := coupledInput p q ω m r d) (B := dist d e)
    (fun k _ => pair_lip _ _ _ _ _ _ _)).isOutput

def rowBalance (φ : ℝ → ℝ) (C p q : ℝ) (m r : ℤ) (s : ℕ) (i j : ℤ)
    (ω : Environment) :=
  Segments.travelBalance φ C (response p q ω m r s i) (response p q ω m r s j)
    (line p q ω m r) (base p q ω m r) (ω (r-1,m)+1) (ω (r,0)+1)

theorem rowBalance_pair (hm : m < 0) (hji : j ≤ i) (ho : Optimal p q ω)
    (ha : Optimal p q (permute (swapPerm m r) ω))
    (hw : ∀ k, ω k ∈ Icc (0 : ℝ) 1)
    (hc : ∀ k, HasCutoff (translate (0,m) ω) (segment (line p q ω m) r 0) s k)
    (hφ : Continuous φ) (hmon : Monotone φ) (hb : ∀ x, |φ x| ≤ C) :
    rowBalance φ C p q m r s i j ω +
      rowBalance φ C p q m r s i j (permute (swapPerm m r) ω) ≤ 0 := by
  obtain ⟨hh,hy,-⟩ := swap_input hm ho ha
  have hbar : base p q (permute (swapPerm m r) ω) m r = base p q ω m r := by
    unfold base bar
    rw [hh,hy]
  unfold rowBalance
  rw [swap_response hm ho ha, swap_response hm ho ha, hbar, hy,
    (swap_weights m r ω).1, (swap_weights m r ω).2]
  have htwo : TwoSites (coupledInput p q ω m r) r := pair_twoSites _ _ _ _
  have hi := pair_output hm ho (hc i)
  have hj := pair_output hm ho (hc j)
  apply Segments.travelBalance_pair (htwo.ordered hji hi hj)
    (response_lip p q ω m r s i).continuous (response_lip p q ω m r s j).continuous
    (htwo.monotone_output hi) (htwo.monotone_output hj) hφ hmon hb (le_max_left _ _)
  · have a := hw (r-1,m)
    exact ⟨by linarith [a.1], by linarith [a.2]⟩
  · have a := hw (r,0)
    exact ⟨by linarith [a.1], by linarith [a.2]⟩

theorem rowBalance_mean (hμ : ConditionB μ) (hp : (∫ z, z ∂μ) < p)
    (hm : m < 0) (hji : j ≤ i)
    (hφ : Continuous φ) (hmon : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hint : Integrable (rowBalance φ C p (Shape.price μ p) m r s i j) (iid μ)) :
    (∫ ω, rowBalance φ C p (Shape.price μ p) m r s i j ω ∂iid μ) ≤ 0 := by
  let f := rowBalance φ C p (Shape.price μ p) m r s i j
  let g := permute (swapPerm m r)
  have hg : MeasurePreserving g (iid μ) (iid μ) := iid_permute μ _
  have hva : Integrable (f ∘ g) (iid μ) :=
    (hg.integrable_comp hint.aestronglyMeasurable).mpr hint
  have hi : (∫ ω, f ω + (f ∘ g) ω ∂iid μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_optimal hμ hp, hg.quasiMeasurePreserving.ae (ae_optimal hμ hp),
      hμ.ae_weights, ae_profile_segment_cutoff hμ hp] with ω ho ha hw hc
    apply rowBalance_pair hm hji ho ha hw _ hφ hmon hb
    intro k
    have hmk : -((-m).toNat : ℤ) = m := by omega
    simpa only [hmk] using! hc (-m).toNat s k r 0
  rw [integral_add hint hva] at hi
  have he : (∫ ω, (f ∘ g) ω ∂iid μ) = ∫ ω, f ω ∂iid μ := by
    have he := integral_map (μ := iid μ) (f := f) hg.measurable.aemeasurable
      (by rw [hg.map_eq]; exact hint.aestronglyMeasurable)
    rw [hg.map_eq] at he
    exact he.symm
  rw [he] at hi
  change (∫ ω, f ω ∂iid μ) ≤ 0
  linarith only [hi]

end LPP.Stationary.Coupling
