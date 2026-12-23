import JumpTubeFollow
import JumpTubeAllTimes
import JumpTubeReceiveRate
import JumpTubeCompare

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem TubeScales.interval_size {a b D z : ℝ} (P : TubeScales a b) (d : ℝ) (h : ℕ)
    (hD : 0 < D) (hz : 1 ≤ z) :
    ((Finset.Icc (P.tubeLeft d h D z) (P.tubeRight d h D z)).card:ℝ) ≤
      (2*P.spread D+5)*z*tubeW d h := by
  let L := P.tubeLeft d h D z
  let U := P.tubeRight d h D z
  have h₁ := (abs_le.mp (P.end_bound (d:=d) (h:=h) hD hz (Or.inl (rfl : L = L)))).1
  have h₂ := (abs_le.mp (P.end_bound (d:=d) (h:=h) hD hz (Or.inr (rfl : U = U)))).2
  have hs := P.spread_pos hD
  have hw := tubeW_pos d h
  have hz' := zero_lt_one.trans_le hz
  change ((Finset.Icc L U).card:ℝ) ≤ _
  rw [Int.card_Icc]
  by_cases he : 0 ≤ U+1-L
  · have hh : (((U+1-L).toNat:ℕ):ℝ) = (U:ℝ)+1-L := by
      exact_mod_cast (Int.toNat_of_nonneg he)
    rw [hh]
    linarith only [h₁,h₂,one_le_mul_of_one_le_of_one_le hz (tubeW_one d h)]
  · rw [Int.toNat_of_nonpos (by omega : U+1-L ≤ 0),Nat.cast_zero]
    positivity

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)
def cellHit {J : Type} (lo hi : J → Icc a b) (m : ℕ) : Set Environment :=
  {ω | ∃ j, ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)}

def TubeLocalization (P : TubeScales (a-1) (b+1)) (c A B C γ : ℝ) : Prop :=
  ∀ (m h : ℕ), 2 ≤ m → P.T₀ ≤ m → 0 < h → h ≤ m → ∀ z : ℝ, 1 ≤ z →
  ∀ d : Icc a b, ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) → (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    (∀ j, |(lo j:ℝ)-d| ≤ c/tubeA d m ∧ |(hi j:ℝ)-d| ≤ c/tubeA d m) →
    ∃ G bad : Set Environment,
      (∀ ω η : Environment, Set.EqOn ω η (pastTube d m h (A*z)) →
        ω ∉ bad → η ∉ bad → ω ∈ cellHit f lo hi m → η ∈ G) ∧
      (LPP.iid LPP.uniformWeights).real G ≤ B*z*tubeW d h/tubeW d m ∧
      (LPP.iid LPP.uniformWeights).real bad + (LPP.iid LPP.uniformWeights).real bad ≤
        C*(m:ℝ)^2*exp (-γ*√z)

theorem tube_expand {x a b : ℝ} (hx : x ∈ Icc a b) : x ∈ Icc (a-1) (b+1) :=
  ⟨(sub_le_self _ zero_le_one).trans hx.1,hx.2.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem tube_localize (hab : a ≤ b) (hBm : 0 < Bm) (P : TubeScales (a-1) (b+1))
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ c A B C γ : ℝ, 0 < c ∧ c ≤ δ₀ ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < γ ∧
      TubeLocalization f P c A B C γ := by
  have hab' : a-1 ≤ b+1 := by linarith
  obtain ⟨Bm',hBm',H⟩ := uniform_stationary_profile_compact (a-1) (b+1) hab'
  have hf (j : Icc (a-1) (b+1)) : Nonempty (UniformTilt Bm' j) := by
    obtain ⟨ν,B,hν,hlim,hrep,hb,hm,_,_⟩ := H j j.property
    exact ⟨⟨ν,B,hν,hlim,hrep,hb,hm⟩⟩
  obtain ⟨C,D,γ,hC,hD,hγ,HT⟩ := uniform_all_trace_error (a-1) (b+1) Bm' P.κ hab' hBm' P.hκ
  obtain ⟨K,δ,hK,hδ,HR⟩ := uniform_tubeReceiveProxy f hab hBm
  let c := min δ₀ (min δ (min P.δ 1 / 2))
  have hc : 0 < c := lt_min hδ₀ (lt_min hδ (half_pos (lt_min P.hδ zero_lt_one)))
  have hs := P.spread_pos hD
  refine ⟨c,2*P.spread D+2,K*(2*P.spread D+5),8*C,γ,hc,min_le_left _ _,
    by positivity,by positivity,by positivity,hγ,?_⟩
  intro m h hm hT hh hhm z hz d J inst lo hi hord hdis hnear
  have hA := tubeA_pos d m
  have hδ' : c ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc : 2*c ≤ min P.δ 1 := by
    have ht : c ≤ min P.δ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let u := 2*c/tubeA d m
  have hu : 0 < u := by unfold u; positivity
  have hu₀ : u ≤ P.δ/tubeA d m :=
    div_le_div_of_nonneg_right (hcc.trans (min_le_left _ _)) hA.le
  have hu₁ : u ≤ 1 := (div_le_iff₀ hA).mpr (by
    rw [one_mul]; exact hcc.trans ((min_le_right _ _).trans (tubeA_one _ _)))
  let d₁ : Icc (a-1) (b+1) := ⟨(d:ℝ)-u,
    ⟨by linarith [d.property.1],by linarith [d.property.2]⟩⟩
  let d₂ : Icc (a-1) (b+1) := ⟨(d:ℝ)+u,
    ⟨by linarith [d.property.1],by linarith [d.property.2]⟩⟩
  have he₁ : |(d₁:ℝ)-d| ≤ P.δ/tubeA d m := by
    change |(d:ℝ)-u-d| ≤ _
    rwa [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hu]
  have he₂ : |(d₂:ℝ)-d| ≤ P.δ/tubeA d m := by
    change |(d:ℝ)+u-d| ≤ _
    rwa [add_sub_cancel_left,abs_of_pos hu]
  let f₁ := Classical.choice (hf d₁)
  let f₂ := Classical.choice (hf d₂)
  have hout (j : J) : (d₁:ℝ) < lo j ∧ (hi j:ℝ) < d₂ := by
    have hr : c/tubeA d m < u := (div_lt_div_iff_of_pos_right hA).mpr (by linarith)
    change (d:ℝ)-u < lo j ∧ (hi j:ℝ) < (d:ℝ)+u
    constructor <;> linarith only [hr,abs_le.mp (hnear j).1,abs_le.mp (hnear j).2]
  obtain ⟨Z,hZ,hgo⟩ := tubeCompare_null f lo hi hord f₁ f₂ hout
  let L := P.tubeLeft d h D z
  let U := P.tubeRight d h D z
  let T := -(h:ℤ)
  let A₁ := traceBad f₁ T L m P.κ D z
  let A₂ := traceBad f₂ T U m P.κ D z
  let A₃ := traceBad f₁ 0 (-1) m P.κ D z
  let A₄ := traceBad f₂ 0 0 m P.κ D z
  let bad := Z ∪ (A₁ ∪ (A₂ ∪ (A₃ ∪ A₄)))
  refine ⟨tubeReceiveProxy f lo hi m h L U,bad,?_,?_,?_⟩
  · intro ω η he hω hη
    have hd := tube_expand d.property
    have hg (ξ : Environment) (hξ : ξ ∉ bad) :
        TubeEnvelopes (pastTube d m h ((2*P.spread D+2)*z)) f₁.B f₂.B ξ T L U :=
      ⟨P.envelope hd d₁.property hh hhm hT he₁ hD hz f₁ (Or.inl rfl)
        (fun h' => hξ (.inr (.inl h'))),
       P.envelope hd d₂.property hh hhm hT he₂ hD hz f₂ (Or.inr rfl)
        (fun h' => hξ (.inr (.inr (.inl h'))))⟩
    exact hgo ω η (fun h' => hω (.inl h')) (fun h' => hη (.inl h')) m h hhm
      _ L U (pastTube_convex _ _ _ _) he (hg ω hω) (hg η hη)
      (P.inner_terminal hd d₁.property hh hhm hT he₁ hD hz f₁ (-1) (Or.inl rfl)
        (fun h' => hω (.inr (.inr (.inr (.inl h')))))).1
      (P.inner_terminal hd d₂.property hh hhm hT he₂ hD hz f₂ 0 (Or.inr rfl)
        (fun h' => hω (.inr (.inr (.inr (.inr h')))))).2
  · have hr' := div_le_div_of_nonneg_right hδ' hA.le
    have hr := HR m hm h d lo hi hord hdis
      (fun j => ⟨(hnear j).1.trans hr',(hnear j).2.trans hr'⟩) L U
    refine hr.trans (div_le_div_of_nonneg_right ?_ (tubeW_pos _ _).le)
    exact (mul_le_mul_of_nonneg_left (P.interval_size d h hD hz) hK.le).trans_eq (by ring)
  · let M := LPP.iid LPP.uniformWeights
    have hh' : M.real bad ≤ 0 +
        (C*(m:ℝ)^2*exp (-γ*√z) + (C*(m:ℝ)^2*exp (-γ*√z) +
        (C*(m:ℝ)^2*exp (-γ*√z) + C*(m:ℝ)^2*exp (-γ*√z)))) := by
      have hmp : 0 < m := by omega
      exact (measureReal_union_le _ _).trans (add_le_add hZ.le
        ((measureReal_union_le _ _).trans (add_le_add (HT _ d₁.property f₁ T L m hmp z hz)
        ((measureReal_union_le _ _).trans (add_le_add (HT _ d₂.property f₂ T U m hmp z hz)
        ((measureReal_union_le _ _).trans (add_le_add (HT _ d₁.property f₁ 0 (-1) m hmp z hz)
        (HT _ d₂.property f₂ 0 0 m hmp z hz))))))))
    exact (add_le_add hh' hh').trans_eq (by ring)

#print axioms tube_localize
end KpzJumpAudit.FiniteLPP
