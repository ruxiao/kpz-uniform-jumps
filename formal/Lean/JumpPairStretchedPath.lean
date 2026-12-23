import JumpPairMoments
import JumpUniformJumpStretched

set_option maxHeartbeats 1300000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- A fixed path needs only a finite set of adjacent increments.
The terminal site is included even for the empty path, so that the
contrapositive also applies at threshold zero. -/
theorem path_jump_control {x y : LPP.Site} (p : LPP.Path x y) :
    ∃ S : Finset LPP.Site, S.Nonempty ∧ ∃ N : ℝ, 0 < N ∧
      ∀ (ω : Environment) (J : LPP.Site → ℝ → ℝ), (∀ z, LocalJumpStep (J z)) →
      ∀ a b t : ℝ, (∀ z ∈ S, (jumpCount (J z) a b : ℝ) < t) →
      (jumpCount (fun r => pathFromJ ω (fun z => J z r) p) a b : ℝ) < N*t := by
  induction p with
  | nil x =>
    refine ⟨{x},Finset.singleton_nonempty _,1,zero_lt_one,?_⟩
    intro ω J hs a b t h
    have ht : 0 < t := (Nat.cast_nonneg _).trans_lt (h x (Finset.mem_singleton_self _))
    change (jumpCount (fun _ => (0:ℝ)) a b : ℝ) < 1*t
    rw [(LocalJumpStep.const 0).jumpCount_eq]
    simpa [jumpPoints,continuousAt_const] using ht
  | @cons x z y e p ih =>
    obtain ⟨S,_,N,hN,h⟩ := ih
    refine ⟨insert (north x) S,Finset.insert_nonempty _ _,1+N,by positivity,?_⟩
    intro ω J hs a b t ht
    let φ := fun (w j : ℝ) => w + max 0 (if z = east x then j else -j)
    let E := fun r => edgeFromJ ω (fun u => J u r) x z
    let V := fun r => pathFromJ ω (fun u => J u r) p
    have hE : LocalJumpStep E := (LocalJumpStep.const (ω x)).map₂ (hs (north x)) φ
    have hV : LocalJumpStep V := pathFromJ_step ω J hs p
    have he : (jumpCount E a b : ℝ) < t := by
      refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) (ht _ (Finset.mem_insert_self _ _))
      have hh := count_map₂_le (LocalJumpStep.const (ω x)) (hs (north x)) φ a b
      have hk : jumpCount (fun _ => ω x) a b = 0 := by
        rw [(LocalJumpStep.const (ω x)).jumpCount_eq]
        simp [jumpPoints,continuousAt_const]
      rw [hk,zero_add] at hh
      exact hh
    have hv : (jumpCount V a b : ℝ) < N*t :=
      h ω J hs a b t (fun u hu => ht u (Finset.mem_insert_of_mem hu))
    rw [add_mul,one_mul]
    refine lt_of_le_of_lt ?_ (add_lt_add he hv)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (count_map₂_le hE hV (· + ·) a b)

/-- The support and multiplier depend only on the endpoints, and the
same two paths work on every compact interval and every sample. -/
theorem pair_jump_control (x y : LPP.Site) :
    ∃ S : Finset LPP.Site, S.Nonempty ∧ ∃ N : ℝ, 0 < N ∧
      ∀ (ω : Environment) (J : LPP.Site → ℝ → ℝ), (∀ z, LocalJumpStep (J z)) →
      ∀ a b t : ℝ, (∀ z ∈ S, (jumpCount (J z) a b : ℝ) < t) →
      ((jumpPoints (fun r => pairFromJ ω (fun z => J z r) x y) a b).ncard : ℝ) < N*t := by
  let p := Classical.choice (LPP.Path.nonempty_iff.mpr (le_sup_left : x ≤ x ⊔ y))
  let q := Classical.choice (LPP.Path.nonempty_iff.mpr (le_sup_right : y ≤ x ⊔ y))
  obtain ⟨S,hS,N,hN,hp⟩ := path_jump_control p
  obtain ⟨T,_,M,hM,hq⟩ := path_jump_control q
  refine ⟨S ∪ T,hS.mono Finset.subset_union_left,N+M,by positivity,?_⟩
  intro ω J hs a b t ht
  have hl := hp ω J hs a b t (fun u hu => ht u (Finset.mem_union_left _ hu))
  have hr := hq ω J hs a b t (fun u hu => ht u (Finset.mem_union_right _ hu))
  rw [← (pairFromJ_step ω J hs x y).jumpCount_eq,add_mul]
  refine lt_of_le_of_lt ?_ (add_lt_add hl hr)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (count_map₂_le (pathFromJ_step ω J hs p)
    (pathFromJ_step ω J hs q) (· - ·) a b)

/-- A finite union transfers the exponent unchanged. No independence
between sites is required. -/
theorem pair_jump_tail {a b C γ β : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (J : LPP.Site → Environment → ℝ → ℝ)
    (hs : ∀ᵐ ω ∂iid uniformWeights, ∀ z, LocalJumpStep (J z ω))
    (h : ∀ z, ∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
      {ω | t ≤ (jumpCount (J z ω) a b : ℝ)} ≤ C*Real.exp (-γ*t^β))
    (x y : LPP.Site) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
      {ω | t ≤ ((jumpPoints (fun r => pairFromJ ω (fun z => J z ω r) x y) a b).ncard : ℝ)}
      ≤ D*Real.exp (-δ*t^β) := by
  obtain ⟨S,hS,N,hN,hctrl⟩ := pair_jump_control x y
  have hcard : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  refine ⟨S.card*C,γ/N^β,by positivity,by positivity,?_⟩
  intro t ht
  let E := fun z => {ω | t/N ≤ (jumpCount (J z ω) a b : ℝ)}
  let μ := iid uniformWeights
  have hsub : {ω | t ≤ ((jumpPoints (fun r => pairFromJ ω (fun z => J z ω r) x y)
      a b).ncard : ℝ)} ≤ᵐ[μ] ⋃ z ∈ S, E z := by
    filter_upwards [hs] with ω hω he
    by_contra hn
    have hsmall (z : LPP.Site) (hz : z ∈ S) : (jumpCount (J z ω) a b : ℝ) < t/N :=
      lt_of_not_ge fun h' => hn (mem_iUnion₂.mpr ⟨z,hz,h'⟩)
    have hh := hctrl ω (fun z => J z ω) hω a b (t/N) hsmall
    rw [mul_div_cancel₀ _ hN.ne'] at hh
    exact hh.not_ge he
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
    ((measureReal_biUnion_finset_le S E).trans ?_)
  calc
    _ ≤ ∑ _z ∈ S, C*Real.exp (-γ*(t/N)^β) :=
      Finset.sum_le_sum fun z _ => h z _ (div_nonneg ht hN.le)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Real.div_rpow ht hN.le,← mul_assoc]
      congr 2
      ring

#print axioms path_jump_control
#print axioms pair_jump_control
#print axioms pair_jump_tail
end KpzJumpAudit.FiniteLPP
