import JumpUniformCharacteristicVisitor

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def VisitTail {ι : Type*} {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j))
    (n : ℕ) (b d v : ℝ) (W : ℕ) (A γ C R S : ℝ) : Prop :=
  ∀ (t : ℤ) (x : ℝ) (l : ℕ), 0 < l →
    (LPP.iid LPP.uniformWeights).real
      (visitorTraceBad slope f t n v x (x+W) b d A (R*l*W) (S*l)) ≤ C * exp (-γ * √l)

def visitorSlopeRadius (r : ℕ) : ℝ :=
  ((r:ℝ)^5/(16*(8*(r:ℝ)^2+1)))/8

theorem visitorSlopeRadius_pos (r : ℕ) (hr : 10 ≤ r) : 0 < visitorSlopeRadius r := by
  have : 0 < r := by omega
  unfold visitorSlopeRadius
  positivity

theorem uniform_visit_linear_tail (a e : ℝ) (hae : a≤ e) (r : ℕ) (hr : 10≤ r)
    (HS : ∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r)
    (Cw Bm : ℝ) (hCw : 0<Cw) (hBm : 0<Bm)
    (HW : ∀ d∈Icc a e,∀ T : ℕ,0<T→
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)≤ Cw*(timeScale T (μ:Measure ℝᵒᵈ) b d)^2) :
    ∃ γ C R S : ℝ, 0 < γ ∧ 0 < C ∧ 0 < R ∧ 0 < S ∧ ∀ d ∈ Icc a e, ∀ _ : UniformTilt Bm d,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      ∀ n : ℕ, 0 < n → ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
        (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j)),
      let A := timeScale n (μ:Measure ℝᵒᵈ) b d
      let W := timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
      (∀ j, |slope j - d| ≤ visitorSlopeRadius r * A / W) →
      VisitTail slope f n b d (uniformContact d) W A γ C R S := by
  obtain ⟨γ,C,D,hγ,hC,hD,H⟩ :=
    uniform_common_characteristic_visitor_bound a e hae r hr HS Cw Bm hCw hBm HW 1
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  have hr0 : 0 < r := by omega
  have hκ : 0 < κ := by unfold κ; positivity
  let P := 2*(8+κ+2)/κ
  have hP : 0 < P := by unfold P; positivity
  refine ⟨γ,C,P+1/2+D,8+κ+1+(κ/4)*(P+1/2+1),hγ,hC,by positivity,by positivity,?_⟩
  intro d hd f₀ μ b n hn ι _ _ slope f A W hclose t x l hl
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ slope Finset.univ_nonempty
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ slope Finset.univ_nonempty
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have HH := H d hd f₀ n hn t x (x+W) l hl' slope f lo hi
    (fun j => ⟨hlo j (Finset.mem_univ _),hhi j (Finset.mem_univ _)⟩)
    (hclose lo) (hclose hi) (by simp [W,μ,b])
  apply le_trans _ HH
  refine measureReal_mono ?_
  rintro ω ⟨j,y,hy,hbad⟩
  refine ⟨j,y,hy,?_⟩
  rintro ⟨hdia,hsc⟩
  apply hbad
  have he : 2*(8+κ+2)*(l:ℝ)/κ = P*l := by unfold P; ring
  constructor
  · intro u w hu hw
    apply le_trans (hdia u w hu hw)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    change 2*(8+κ+2)*(l:ℝ)/κ+1/2+D ≤ (P+1/2+D)*l
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hl' hD.le]
  · apply hsc.trans
    change (8+κ)*(l:ℝ)+l+(κ/4)*(2*(8+κ+2)*(l:ℝ)/κ+1/2+1) ≤ _
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hl' hκ.le]

#print axioms uniform_visit_linear_tail
end KpzJumpAudit.FiniteLPP
