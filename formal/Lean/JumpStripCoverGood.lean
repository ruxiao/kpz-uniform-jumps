import JumpStripGoodBound
import JumpMiddleRepeatedLoss

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- The same finite family of good strip events confines high paths
and gives simultaneous upper bounds for the two uncovered time
pieces. Includes all moving shifts rather than only one start. -/
def goodStripFamily (N T : ℕ) (μ : Measure ℝᵒᵈ)
    (b d K κ z x0 : ℝ) (W L : ℕ) : Set (Site N→ℝᵒᵈ) :=
  ⋂ j ∈ Finset.range (2*L+1),
    (normalizedStartStrip N T μ b d K κ (x0+((j:ℝ)-L)*W) z)ᶜ

theorem goodStripFamily_measurable (N T : ℕ) (μ : Measure ℝᵒᵈ)
    (b d K κ z x0 : ℝ) (W L : ℕ) : MeasurableSet (goodStripFamily N T μ b d K κ z x0 W L) :=
  (Finset.range (2*L+1)).measurableSet_biInter fun j _ =>
    (normalizedStartStrip_measurable N T μ b d K κ _ z).compl

theorem goodStripFamily_upper (N T : ℕ) (μ : Measure ℝᵒᵈ)
    (b d K κ z x0 : ℝ) (W L : ℕ) : IsUpperSet (goodStripFamily N T μ b d K κ z x0 W L) := by
  intro x y hxy hx
  simp only [goodStripFamily,mem_iInter] at hx ⊢
  exact fun j hj => (normalizedStartStrip_lower N T μ b d K κ _ z).compl hxy (hx j hj)

theorem goodStripFamily_probability (N T : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (b d K κ z x0 ε : ℝ) (W L : ℕ)
    (H : ∀ j<2*L+1,
      (Measure.infinitePi (fun _ : Site N=>μ)).real
        (normalizedStartStrip N T μ b d K κ (x0+((j:ℝ)-L)*W) z)≤ε) :
    1-(2*(L:ℝ)+1)*ε≤(Measure.infinitePi (fun _ : Site N=>μ)).real
      (goodStripFamily N T μ b d K κ z x0 W L) := by
  let P := Measure.infinitePi (fun _ : Site N=>μ)
  let E := fun j : ℕ => normalizedStartStrip N T μ b d K κ (x0+((j:ℝ)-L)*W) z
  have hgood : goodStripFamily N T μ b d K κ z x0 W L = (⋃ j∈Finset.range (2*L+1),E j)ᶜ := by
    ext ω
    simp [goodStripFamily,E]
  have hmeas : MeasurableSet (⋃ j∈Finset.range (2*L+1),E j) :=
    (Finset.range (2*L+1)).measurableSet_biUnion fun j _ =>
      normalizedStartStrip_measurable N T μ b d K κ _ z
  have hbad : P.real (⋃ j∈Finset.range (2*L+1),E j)≤(2*(L:ℝ)+1)*ε := by
    calc
      _ ≤ ∑ j∈Finset.range (2*L+1),P.real (E j) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j∈Finset.range (2*L+1),ε := Finset.sum_le_sum fun j hj=>H j (Finset.mem_range.mp hj)
      _ = _ := by simp
  rw [hgood,measureReal_compl hmeas,probReal_univ]
  linarith

theorem goodStripFamily_at (N T : ℕ) (μ : Measure ℝᵒᵈ)
    (b d K κ z x0 : ℝ) (W L j : ℕ) {ω : Site N→ℝᵒᵈ}
    (h : ω∈goodStripFamily N T μ b d K κ z x0 W L) (hj : j<2*L+1) :
    ω∈(normalizedStartStrip N T μ b d K κ (x0+((j:ℝ)-L)*W) z)ᶜ :=
  mem_iInter.mp (mem_iInter.mp h j) (Finset.mem_range.mpr hj)

theorem cover_real_window (x0 x : ℝ) (W L : ℕ) (hW : 0<W)
    (hx : x0-(L:ℝ)*W≤x ∧ x≤x0+((L:ℝ)+1)*W) :
    ∃ j<2*L+1,x0+((j:ℝ)-L)*W≤x ∧ x≤x0+((j:ℝ)-L)*W+W := by
  let y := (x-(x0-(L:ℝ)*W))/W
  have hw : (0:ℝ)<W := by exact_mod_cast hW
  have hy : 0≤y := div_nonneg (sub_nonneg.mpr hx.1) hw.le
  have hy' : y≤2*(L:ℝ)+1 := (div_le_iff₀ hw).mpr (by linarith only [hx.2])
  let j := min (2*L) ⌊y⌋₊
  have h1 : (j:ℝ)≤y := (by exact_mod_cast min_le_right (2*L) ⌊y⌋₊ : (j:ℝ)≤⌊y⌋₊).trans (Nat.floor_le hy)
  have h2 : y≤(j:ℝ)+1 := by
    by_cases hc : ⌊y⌋₊≤2*L
    · unfold j; rw [min_eq_right hc]; exact (Nat.lt_floor_add_one y).le
    · unfold j; rw [min_eq_left (by omega)]; push_cast; exact hy'
  refine ⟨j,by unfold j; have := min_le_left (2*L) ⌊y⌋₊;omega,?_⟩
  have h3 := (le_div_iff₀ hw).mp h1
  have h4 := (div_le_iff₀ hw).mp h2
  constructor <;> linarith only [h3,h4]

#print axioms goodStripFamily_probability
#print axioms cover_real_window
end KpzJumpAudit.FiniteLPP
