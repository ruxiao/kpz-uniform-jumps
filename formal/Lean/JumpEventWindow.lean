import JumpEventScale

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

def EventWindowBound (p : ℕ) (c D : ℝ) : Prop :=
  ∀ (u : ℝ), 1 ≤ u → ∀ (H : Set Environment), MeasurableSet H →
  ∀ m l n : ℕ, 0 < m → ((l=0 ∧ m=1 ∧ n=m) ∨ (l=2*m ∧ n=2*m)) →
  ∀ d : Icc a b, ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) →
    (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    (∀ j, |(lo j:ℝ) - d| ≤ c/birthScale m d ∧ |(hi j:ℝ) - d| ≤ c/birthScale m d) →
    (∑ j, (LPP.iid LPP.uniformWeights).real
      (H ∩ ageWindow (f (lo j)).B (f (hi j)).B l (2*n))) ≤
    (D * (u^(p+1)*(LPP.iid LPP.uniformWeights).real H + 1/u^p)) * (c / birthScale m d)

theorem age_rate_from_local {r : ℕ} {ε K C₁ C₂ C₃ : ℝ}
    (hs : BirthScaleComparison a b r C₁ C₂ C₃) (h₂ : 0 < C₂)
    (hlocal : LocalBirthBound f r ε K) (m : ℕ) (hm : 0 < m) (d : Icc a b)
    {J : Type} [Fintype J] (lo hi : J → Icc a b)
    (hord : ∀ j, lo j ≤ hi j)
    (hdis : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (hclose : ∀ j, |(lo j:ℝ) - d| ≤ ε * birthScale m d / birthWidth r m d ∧
      |(hi j:ℝ) - d| ≤ ε * birthScale m d / birthWidth r m d)
    (H : Set Environment) :
    birthScale m d ^ 2 * (∑ j, (LPP.iid LPP.uniformWeights).real
      (H ∩ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (2*(2*m)))) ≤ 2*C₂*K := by
  let M := LPP.iid LPP.uniformWeights
  let P := fun j k => M.real (actualBirthSurvival (f (lo j)).B (f (hi j)).B k)
  let W := (birthWidth r m d:ℝ)
  have hw : 0 < W := by unfold W; exact_mod_cast hs.width_pos m hm d
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsum :
      (∑ j, M.real (H ∩ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (2*(2*m)))) ≤ 2*K/W := by
    calc
      _ ≤ ∑ j, ∑ k ∈ Finset.Ico (2*m) (2*(2*m)), P j k :=
        Finset.sum_le_sum fun j _ =>
          (measureReal_mono inter_subset_right).trans_eq (ageWindow_rate (f (lo j)) (f (hi j)) (hord j) _ _)
      _ ≤ ∑ _k ∈ Finset.Ico (2*m) (2*(2*m)), K/(m*W) := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro k hk
        apply (le_div_iff₀ (by positivity)).mpr
        rw [mul_comm]
        exact hlocal m k hm (Finset.mem_Ico.mp hk).1 d lo hi hord hdis hclose
      _ = 2*K/W := by
        rw [Finset.sum_const,Nat.card_Ico, nsmul_eq_mul,show 2*(2*m)-2*m = 2*m by omega]
        push_cast
        field_simp
  refine (mul_le_mul (hs m hm d).2.1 hsum (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
    (by positivity)).trans_eq ?_
  change C₂*W*(2*K/W) = _
  field_simp

theorem uniform_event_window_bound (hab : a ≤ b) (hBm : 0 < Bm) (p : ℕ) :
    ∃ c D B : ℝ, 0 < c ∧ 0 < D ∧ 0 < B ∧
      (∀ m : ℕ, 0 < m → ∀ d : Icc a b, birthScale m d ≤ B * ↑(3*m+1:ℕ)) ∧
      EventWindowBound f p c D := by
  obtain ⟨r,ε,C₁,C₂,C₃,hr,hε,h₁,h₂,h₃,hs,HV⟩ :=
    uniform_joint_visitor_compact a b Bm hab hBm f
  obtain ⟨K,hK,HK⟩ := HV 1
  have hlocal : LocalBirthBound f r ε K := by
    intro m k hm hmk d J inst lo hi hord hdis hclose
    cases isEmpty_or_nonempty J with
    | inl h => simpa using hK
    | inr h =>
      let g : J ⊕ J → Icc a b := Sum.elim lo hi
      let slope := fun j => (g j : ℝ)
      let F := fun j => f (g j)
      have hd (j : J ⊕ J) : |slope j - d| ≤ ε * birthScale m d / birthWidth r m d := by
        cases j with
        | inl j => exact (hclose j).1
        | inr j => exact (hclose j).2
      have hv := uniform_contact_interior d
      have hb := birthBox_rate_le_visitorMiddle slope F Sum.inl Sum.inr
        (fun j => hord j) (fun i j hne => hdis i j hne)
        m k (birthWidth r m d) hmk (uniformContact d) 0 ⟨hv.1.le,hv.2.le⟩
      have H' := HK m hm d slope F hd
      simp only [zero_add] at hb
      simp only [pow_one] at H'
      exact hb.trans H'
  obtain ⟨K',hK',Hq⟩ := HV (2*p+1)
  let c := ε/(2*C₃)
  let B := 2*C₂*K + (4*C₂)^2*(1+K')
  have hc : 0 < c := by unfold c; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨c,(B+K'+1)/c,C₂,hc,by positivity,h₂,hs.bound h₂,?_⟩
  intro u hu H hH m l n hm hml d J inst lo hi hord hdis hclose
  let M := LPP.iid LPP.uniformWeights
  let X := ∑ j, M.real (H ∩ ageWindow (f (lo j)).B (f (hi j)).B l (2*n))
  have hA := zero_lt_one.trans_le (birthScale_ge_one m d)
  have hn : 0 < n := by omega
  have hw := hs.width_pos n hn d
  have hq (t : ℝ) (ht : 1 ≤ t) : X ≤ t*M.real H + K'/t^(2*p) := by
    cases isEmpty_or_nonempty J with
    | inl h =>
      have ht' : 0 < t := by linarith
      have hy : 0 ≤ M.real H := measureReal_nonneg
      simp only [X,Finset.univ_eq_empty,Finset.sum_empty]
      positivity
    | inr h =>
      let g : J ⊕ J → Icc a b := Sum.elim lo hi
      let slope := fun j => (g j : ℝ)
      let F := fun j => f (g j)
      have hd (j : J ⊕ J) : |slope j - d| ≤ ε * birthScale n d / birthWidth r n d := by
        apply le_trans _ (hs.radius h₃ ε hε m n hm (by omega) d)
        cases j with
        | inl j => exact (hclose j).1
        | inr j => exact (hclose j).2
      have hv := uniform_contact_interior d
      have hY := ageCount_le_middle slope F Sum.inl Sum.inr
        (fun j => hord j) (fun i j hne => hdis i j hne) l n (birthWidth r n d) (uniformContact d)
        ⟨hv.1.le,hv.2.le⟩ hw
      let x := ⌈uniformContact d * (↑(3*n:ℕ):ℝ)⌉
      let E := fun j => ageWindow (f (lo j)).B (f (hi j)).B l (2*n)
      refine event_moment_transfer M H hH E
        (fun j => ageWindow_measurable _ _ (f (lo j)).rep.1 (f (hi j)).rep.1 _ _)
        _ (LPP.iid_translate LPP.uniformWeights (-(LPP.site x (3*n:ℕ)))) _
        (visitorMiddle_measurable slope F (3*n) n (2*n) (uniformContact d) 0 (birthWidth r n d))
        (visitorCandidates (3*n) 0 (birthWidth r n d)).card ?_ p K' t ht hY (Hq n hn d slope F hd)
      exact fun ω => Finset.card_image_le.trans (Finset.card_filter_le _ _)
  apply event_interpolate _ _ B K' X _ _ p hA hc hB hK' measureReal_nonneg hu _ (hq u hu)
  rcases hml with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hx := hq 1 le_rfl
    simp only [one_mul,one_pow,div_one] at hx
    have hm' : M.real H ≤ 1 := measureReal_le_one
    have hA' : birthScale 1 d ≤ 4*C₂ := by
      simpa [mul_comm] using hs.bound h₂ 1 (by omega) d
    have hxn : 0 ≤ X := Finset.sum_nonneg fun _ _ => measureReal_nonneg
    exact (mul_le_mul (pow_le_pow_left₀ hA.le hA' 2)
      (hx.trans (add_le_add hm' le_rfl)) hxn (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  · have hc' := hs.radius h₃ ε hε m m hm (Or.inl rfl) d
    refine (age_rate_from_local f hs h₂ hlocal m hm d lo hi hord hdis ?_ H).trans
      (le_add_of_nonneg_right (by positivity))
    exact fun j => ⟨(hclose j).1.trans hc',(hclose j).2.trans hc'⟩

#print axioms age_rate_from_local
#print axioms uniform_event_window_bound
end KpzJumpAudit.FiniteLPP
