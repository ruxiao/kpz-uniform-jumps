import JumpEventWindow
import JumpEventRefine
import JumpEventGrid

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

theorem event_window_cover {p : ℕ} {B c D : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hD : 0 < D)
    (hb : ∀ m : ℕ, 0 < m → ∀ d : Icc a b, birthScale m d ≤ B * ↑(3*m+1:ℕ))
    (h : EventWindowBound f p c D) (u : ℝ) (hu : 1 ≤ u)
    (H : Set Environment) (hH : MeasurableSet H)
    (m l n : ℕ) (hm : 0 < m) (hml : (l=0 ∧ m=1 ∧ n=m) ∨ (l=2*m ∧ n=2*m))
    {J : Type} [Fintype J] (lo hi : J → Icc a b)
    (hord : ∀ j, lo j ≤ hi j)
    (hdis : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (hstep : ∀ j, (hi j:ℝ) - lo j ≤ c / (B*↑(3*m+1:ℕ)) / 2) :
    (∑ j, (LPP.iid LPP.uniformWeights).real
      (H ∩ ageWindow (f (lo j)).B (f (hi j)).B l (2*n))) ≤
    (2*D*((b+c/4)-(a-c/4))) * (u^(p+1)*(LPP.iid LPP.uniformWeights).real H + 1/u^p) := by
  let x := fun j => (lo j:ℝ)
  let R := fun j => c / birthScale m (lo j)
  let M := LPP.iid LPP.uniformWeights
  let P := fun j => M.real (H ∩ ageWindow (f (lo j)).B (f (hi j)).B l (2*n))
  let A := u^(p+1)*M.real H + 1/u^p
  have hu' : 0 < u := by linarith
  have hy : 0 ≤ M.real H := measureReal_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have ha (i : J) : 0 < birthScale m (lo i) := zero_lt_one.trans_le (birthScale_ge_one _ _)
  have hr (i : J) : 0 < R i := div_pos hc (ha i)
  have hnear (i : J) (t : Finset J) (ht : ∀ j ∈ t, |x j - x i| ≤ R i / 2) :
      ∑ j ∈ t, P j ≤ (D*A) * R i := by
    rw [← Finset.sum_coe_sort t P]
    apply h u hu H hH m l n hm hml (lo i) (fun p : t => lo p) (fun p : t => hi p)
      (fun p => hord p) (fun p q hpq => hdis p q (fun h => hpq (Subtype.ext h)))
    intro j
    have hj := abs_le.mp (ht j j.property)
    have h₀ : c / (B*↑(3*m+1:ℕ)) ≤ R i := div_le_div_of_nonneg_left hc.le (ha i) (hb m hm (lo i))
    have h₁ : (hi j:ℝ) - x j ≤ R i / 2 :=
      (hstep j).trans (div_le_div_of_nonneg_right h₀ (by norm_num))
    have h₂ : x j ≤ (hi j:ℝ) := hord j
    change |x j - x i| ≤ R i ∧ |(hi j:ℝ) - x i| ≤ R i
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith only [hj.1,hj.2,h₁,h₂,hr i]
  have hfit (i : J) (_ : i ∈ Finset.univ) :
      a - c/4 ≤ x i - R i/4 ∧ x i + R i/4 ≤ b + c/4 := by
    have hR : R i ≤ c := div_le_self hc.le (birthScale_ge_one _ _)
    have ha' : a ≤ x i := (lo i).property.1
    have hb' : x i ≤ b := (lo i).property.2
    constructor <;> linarith
  refine (birth_finite_cover x R P (D*A) (by positivity) hr hnear Finset.univ
    (a-c/4) (b+c/4) (by linarith) hfit).trans_eq ?_
  unfold A M
  ring

theorem age_dyadic_sum {J : Type} [Fintype J] (lo hi : J → Icc a b)
    (H : Set Environment) (N : ℕ) (U : ℝ)
    (h : ∀ m l n : ℕ, 0 < m → m ≤ 2^N →
      ((l=0 ∧ m=1 ∧ n=m) ∨ (l=2*m ∧ n=2*m)) →
      (∑ j, (LPP.iid LPP.uniformWeights).real
        (H ∩ ageWindow (f (lo j)).B (f (hi j)).B l (2*n))) ≤ U) :
    (∑ j, (LPP.iid LPP.uniformWeights).real (H ∩ originChange (f (lo j)).B (f (hi j)).B)) ≤
    (∑ j, (LPP.iid LPP.uniformWeights).real
        (lateChange (f (lo j)).B (f (hi j)).B (2^(N+1)))) + (N+1:ℝ)*U := by
  let M := LPP.iid LPP.uniformWeights
  let E := fun j l n => H ∩ ageWindow (f (lo j)).B (f (hi j)).B l n
  have hs (r : ℕ) (hr : r ≤ N) :
      (∑ j, M.real (E j 0 (2^(r+1)))) ≤ (r+1:ℝ)*U := by
    induction r with
    | zero =>
      simpa only [Nat.cast_zero,zero_add,one_mul,pow_one,Nat.mul_one] using
        h 1 0 1 (by omega) (show 0 < 2^N by positivity) (Or.inl ⟨rfl,rfl,rfl⟩)
    | succ r ih =>
      let m : ℕ := 2^r
      have h₁ := ih (by omega)
      have h₂ := h m (2*m) (2*m) (by unfold m; positivity)
        (Nat.pow_le_pow_right (by omega) (show r ≤ N by omega)) (Or.inr ⟨rfl,rfl⟩)
      have he : 2^(r+1) = 2*m := by unfold m; ring
      have he' : 2^(r+1+1) = 2*(2*m) := by rw [pow_succ,he]; ring
      rw [he']
      rw [he] at h₁
      have h₃ := add_le_add h₁ h₂
      rw [← Finset.sum_add_distrib] at h₃
      refine (Finset.sum_le_sum ?_).trans (h₃.trans_eq ?_)
      · intro j _
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        rintro ω ⟨hw,hk⟩
        obtain ⟨k,hk,hb⟩ := mem_iUnion₂.mp hk
        obtain ⟨_,hk'⟩ := Finset.mem_Ico.mp hk
        by_cases hx : k < 2*m
        · exact Or.inl ⟨hw,mem_iUnion₂.mpr ⟨k,Finset.mem_Ico.mpr ⟨by omega,hx⟩,hb⟩⟩
        · exact Or.inr ⟨hw,mem_iUnion₂.mpr ⟨k,Finset.mem_Ico.mpr ⟨by omega,hk'⟩,hb⟩⟩
      · push_cast
        ring
  refine le_trans ?_ (add_le_add le_rfl (hs N le_rfl))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro ω ⟨hH,hω⟩
  by_cases he : ω ∈ E j 0 (2^(N+1))
  · exact Or.inr he
  · refine Or.inl ⟨hω,fun hm => he ⟨hH,?_⟩⟩
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_Ico.mpr ⟨Nat.zero_le _,Finset.mem_range.mp hk⟩,hk'⟩

#print axioms event_window_cover
#print axioms age_dyadic_sum
end KpzJumpAudit.FiniteLPP
