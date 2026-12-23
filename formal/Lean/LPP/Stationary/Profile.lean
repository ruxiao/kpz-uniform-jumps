module

public import LPP.LowerTail.FreeScore
public import LPP.Stationary.Limit
import Mathlib.Tactic.Linarith

/-!
# Deterministic boundary data and finite-depth row updates, pp. 31, 34–35

Both axes are reversed. The initial profile, extended to the upper half-plane,
is -p i. Below it we maximize over paths terminating in row -1, counting both
endpoints. The environment uses the original weights, already adjusted
as on p. 34. Finiteness and attainment were proved without stationary inputs.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open LPP.LowerTail

namespace LPP.Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {x y : Site}

def profile (p q : ℝ) (ω : Environment) (x : Site) : ℝ :=
  if h : x.2 < 0 then
    freeScore p q (neg_pos.mpr h) (translate x ω) - p*x.1 - q*x.2
  else -p*x.1

theorem profile_boundary (p q : ℝ) (ω : Environment) (hx : 0 ≤ x.2) :
    profile p q ω x = -p*x.1 := by simp [profile, not_lt.mpr hx]

theorem measurable_profile (p q : ℝ) (x : Site) : Measurable (fun ω => profile p q ω x) := by
  unfold profile
  split
  · exact (((measurable_freeScore ..).comp (show Measurable (translate x) by
      unfold translate; fun_prop)).sub measurable_const).sub measurable_const
  · exact measurable_const

theorem integrable_profile (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (x : Site) :
    Integrable (fun ω => profile p (Shape.price μ p) ω x) (iid μ) := by
  unfold profile
  split
  next h =>
    have hi := (freeScore_spec hμ hp (neg_pos.mpr h)).2.1
    exact ((((iid_translate μ x).integrable_comp hi.aestronglyMeasurable).mpr hi).sub
      (integrable_const _)).sub (integrable_const _)
  · exact integrable_const _

theorem expected_profile_le (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hx : x.2 ≤ 0) :
    (∫ ω, profile p (Shape.price μ p) ω x ∂iid μ) ≤ -p*x.1 - Shape.price μ p*x.2 := by
  rcases hx.eq_or_lt with hx | hx
  · simp [profile_boundary p _ _ hx.ge, hx]
  obtain ⟨-,hi,he,-⟩ := freeScore_spec hμ hp (neg_pos.mpr hx)
  have hc := ((iid_translate μ x).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hpull := integral_map_of_stronglyMeasurable (iid_translate μ x).measurable
    (μ := iid μ) (measurable_freeScore p (Shape.price μ p) (neg_pos.mpr hx)).stronglyMeasurable
  rw [(iid_translate μ x).map_eq] at hpull
  simp only [profile, dite_eq_left hx]
  simp only [Function.comp_def] at hc
  have ha : Integrable (fun ω => freeScore p (Shape.price μ p) (neg_pos.mpr hx) (translate x ω)
      - p*x.1) (iid μ) := hc.sub (integrable_const _)
  rw [integral_sub ha (integrable_const _), integral_sub hc (integrable_const _), ← hpull]
  simp only [integral_const, probReal_univ, one_smul]
  linarith only [he]

def payoff (ω : Environment) (p : ℝ) (h : x ≤ y) :=
  passage ω h + ω y - p * y.1

private theorem payoff_congr (ω : Environment) (p : ℝ) {z : Site}
    (h : x ≤ y) (h' : x ≤ z) (e : y = z) : payoff ω p h = payoff ω p h' := by
  subst z
  rfl

private def terminal (x : Site) (n : ℕ) : Site := ((n : ℤ), -x.2 - 1) + x

private theorem terminal_row (x : Site) (n : ℕ) : (terminal x n).2 = -1 := by
  simp only [terminal, Prod.snd_add]; omega

private theorem terminal_le (hx : x.2 < 0) (n : ℕ) : x ≤ terminal x n := by
  simp only [terminal, Prod.le_def, Prod.fst_add, Prod.snd_add]
  omega

private theorem terminal_payoff (ω : Environment) (p q : ℝ) (hx : x.2 < 0) (n : ℕ) :
    endpointValue (translate x ω) p q (neg_pos.mpr hx) (Int.natCast_nonneg n)
      - p*x.1 - q*x.2 = payoff ω p (terminal_le hx n) := by
  have h0 : ((0,0) : Site) + x = x := zero_add x
  simp [endpointValue, rowValue, passage_translate, payoff, terminal, translate, h0]
  ring

/-- Exact variational characterization on one common event, including all starts. -/
def Optimal (p q : ℝ) (ω : Environment) : Prop :=
  ∀ x : Site, x.2 < 0 →
    (∀ y : Site, y.2 = -1 → ∀ h : x ≤ y, payoff ω p h ≤ profile p q ω x) ∧
    ∃ (y : Site) (_ : y.2 = -1) (h : x ≤ y), profile p q ω x = payoff ω p h

theorem ae_optimal (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, Optimal p (Shape.price μ p) ω := by
  unfold Optimal
  refine ae_all_iff.mpr fun x => ?_
  by_cases hx : x.2 < 0
  · have ht := (iid_translate μ x).quasiMeasurePreserving
    filter_upwards [ht.ae (freeScore_spec hμ hp (neg_pos.mpr hx)).1,
      ht.ae (freeScore_attained hμ hp (neg_pos.mpr hx))] with ω hs ha
    intro _
    simp only [profile, dite_eq_left hx]
    constructor
    · intro y hy h
      let n := (y.1 - x.1).toNat
      have he : y = terminal x n := by
        apply Prod.ext
        · have := h.1
          simp only [terminal, Prod.fst_add, n]
          omega
        · exact hy.trans (terminal_row x n).symm
      have ht' := payoff_congr ω p h (terminal_le hx n) he
      rw [ht', ← terminal_payoff ω p (Shape.price μ p) hx n]
      exact sub_le_sub (sub_le_sub ((free_le_iff hs _).mp le_rfl n) le_rfl) le_rfl
    · obtain ⟨n,hn⟩ := ha
      exact ⟨_, terminal_row x n, terminal_le hx n, by
        rw [hn]; exact terminal_payoff ω p _ hx n⟩
  · exact Eventually.of_forall fun _ hh => False.elim (hx hh)

variable {ω : Environment} {z : Site}

theorem Optimal.child_le (ho : Optimal p q ω) (hx : x.2 < 0) (e : Step x z) :
    ω x + profile p q ω z ≤ profile p q ω x := by
  by_cases hz : z.2 < 0
  · obtain ⟨y, hy, hzy, he⟩ := (ho z hz).2
    obtain ⟨a, ha⟩ := exists_geodesic ω hzy
    have h := (ho x hx).1 y hy (e.le.trans hzy)
    have hb := (Path.cons e a).departure_le ω
    rw [Path.departure_cons, ha] at hb
    unfold payoff at he h
    linarith only [h, he, hb]
  · rcases e with rfl | rfl
    · exact (hz hx).elim
    · have hy : x.2 = -1 := by simp only [north] at hz; omega
      have h := (ho x hx).1 x hy le_rfl
      rw [profile_boundary _ _ _ (not_lt.mp hz)]
      simp only [payoff, passage_self] at h
      simp only [north]
      linarith only [h]

private theorem Optimal.path_le (ho : Optimal p q ω) (a : Path x y) (hy : y.2 = -1) :
    a.departure ω + ω y - p * y.1 ≤
      ω x + max (profile p q ω (east x)) (profile p q ω (north x)) := by
  cases a with
  | nil x =>
    refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
    rw [profile_boundary _ _ _ (by simp [north, hy]), Path.departure_nil]
    simp only [north]
    linarith
  | @cons x z y e a =>
    have hz : z.2 < 0 := by have := a.le.2; omega
    have h := (ho z hz).1 y hy a.le
    have he : profile p q ω z ≤ max (profile p q ω (east x)) (profile p q ω (north x)) := by
      rcases e with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [Path.departure_cons]
    unfold payoff at h
    linarith only [he,h,a.departure_le ω]

theorem Optimal.recursion (ho : Optimal p q ω) (hx : x.2 < 0) :
    profile p q ω x = ω x + max (profile p q ω (east x)) (profile p q ω (north x)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy, hxy, he⟩ := (ho x hx).2
    obtain ⟨a, ha⟩ := exists_geodesic ω hxy
    rw [he, payoff, ← ha]
    exact ho.path_le a hy
  · rw [add_max]
    exact max_le (ho.child_le hx (Or.inl rfl)) (ho.child_le hx (Or.inr rfl))

theorem profile_translate (p q : ℝ) (ω : Environment) (x : Site) (i : ℤ) :
    profile p q (translate (i,0) ω) x = profile p q ω (x+(i,0)) + p*i := by
  have ht : translate x (translate (i,0) ω) = translate (x+(i,0)) ω := by
    funext z; simp only [translate, add_assoc]
  simp only [profile, ht, Prod.snd_add, Prod.fst_add, add_zero, Int.cast_add]
  split <;> ring

end LPP.Stationary
