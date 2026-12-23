import JumpTubeChoose
import JumpTubeBandBudget
import JumpTubeIndependentCell
import JumpTubeIndependentBandSum
import JumpTubeGridSum

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- On every amplitude band, the angular cells are controlled jointly.
Only deterministic gaps are charged in the resampled arrays. -/
theorem uniform_tube_band_tail (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ c : ℝ, 0 < c ∧ TubeBandTail f c := by
  obtain ⟨P⟩ := uniform_tube_scales (a-1) (b+1) (by linarith)
  obtain ⟨F,β,δ,hF,hβ,hδ,hcell⟩ := uniform_tube_cell_tail f hab hBm
  obtain ⟨c,A,B,C,γ,hc,hc',hA,hB,hC,hγ,hloc⟩ := tube_localize f hab hBm P δ hδ
  obtain ⟨p₀,r,D,hD,hbudget⟩ := tube_band_budget P A (tubePrice P B c) c C γ F β hA
    (tubePrice_pos P hB hc) hc hC hγ hF hβ
  refine ⟨c,hc,p₀,r,D,hD,?_⟩
  intro p hp m hm hmp J inst lo hi hord hdis L G t hN
  obtain ⟨z,q,g,l,hz,hq,hg,hl,hsize,hcost,hgK,herr,hmax,hD'⟩ := hbudget p hp
  let N := G.N t
  let S := G.S t
  let E : Fin N → Set Environment := fun i =>
    cellHit f (fun j : ↥(S i) => lo j) (fun j : ↥(S i) => hi j) m
  let V : Fin N → Environment → ℕ := fun i ω =>
    ((S i).filter fun j => ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)).card
  have hz' := zero_lt_one.trans_le hz
  have hk := tubePrice_pos P hB hc
  have hE : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ i, 0 < V i ω → ω ∈ E i := by
    apply Filter.Eventually.of_forall
    intro ω i h
    obtain ⟨j,hj⟩ := Finset.card_pos.mp h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨j,h₁⟩,h₂⟩

  have hnon (i : Fin N) (he : (E i).Nonempty) : (G.S t i).Nonempty := by
    obtain ⟨ω,j,_⟩ := he
    exact ⟨j.val,j.property⟩
  have hmax' (i : Fin N) : (LPP.iid LPP.uniformWeights).real {ω | (l:ℝ)^20 < (V i ω:ℝ)} ≤ exp (-2*(↑(2*p:ℕ):ℝ)) :=
    (hcell hc' m hm lo hi hord hdis L G t i l hl).trans hmax
  have hN' : (N:ℝ) ≤ exp (↑(2*p:ℕ):ℝ) := by push_cast; exact hN
  let err := C*((2:ℝ)^p)^2*exp (-γ*√z)
  have hchain (w : Fin (2*p+1) → Fin N) (_ : StrictMono w) (hs : TubeSpaced g w)
      (he : ∀ i,(E (w i)).Nonempty) :
      TubeProxySelection E w (tubePrice P B c * z * q) err := by
    refine tube_select P E (G.d t) hm hq hg hc (by positivity : 0 < (2:ℝ)^t.val) hB hz
      (by positivity : 0 < A*z) hsize hcost
      (fun i hei => (G.band t i (hnon i hei)).1)
      (fun i j hei hej => G.gap t i j (hnon i hei) (hnon j hej)) ?_ w hs he
    intro i h hT hh hhm
    obtain ⟨Y,bad,hgo,hY,hbad⟩ := hloc m h hm hT hh hhm z hz (G.d t i)
      (fun j : ↥(S i) => lo j) (fun j : ↥(S i) => hi j)
      (fun j => hord j) (fun j k hjk => hdis _ _ (fun he => hjk (Subtype.ext he)))
      (fun j => G.near t i j j.property)
    refine ⟨Y,bad,hgo,hY,hbad.trans ?_⟩
    have hmp' : (m:ℝ) ≤ (2:ℝ)^p := by exact_mod_cast hmp
    unfold err
    gcongr
  have Htot := tube_sum_exponential_nonempty V E hE (by positivity : (0:ℝ) < (l:ℝ)^20)
    hmax' (show 0 < g by omega) (by positivity : 0 ≤ tubePrice P B c * z * q)
    (by unfold err; positivity : 0 ≤ err) hgK hN' herr hchain
  refine (measureReal_mono ?_).trans (Htot.trans ?_)
  · intro ω hω
    exact hD'.trans hω
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) p]

theorem uniform_age_grid_tail (hab : a ≤ b) (hBm : 0 < Bm) : TubeAgeGridTail f := by
  obtain ⟨c,hc,h⟩ := uniform_tube_band_tail f hab hBm
  exact tubeAgeGridTail_of_band f hab hc h

#print axioms uniform_tube_band_tail
#print axioms uniform_age_grid_tail
end KpzJumpAudit.FiniteLPP
