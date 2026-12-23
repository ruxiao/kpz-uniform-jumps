import JumpMonge

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Any discrete midpoint-convex real profile has interval sublevels. -/
theorem midpoint_convex_interval (F : ℕ → ℝ) (N : ℕ)
    (hconv : ∀ j, 0 < j → j < N → 2*F j ≤ F (j-1)+F (j+1))
    (l m r : ℕ) (hlm : l ≤ m) (hmr : m ≤ r) (hr : r ≤ N) (V : ℝ)
    (hl : F l ≤ V) (hh : F r ≤ V) : F m ≤ V := by
  classical
  by_contra! hbad
  let I := Finset.Icc l r
  have hmI : m ∈ I := Finset.mem_Icc.mpr ⟨hlm,hmr⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image I F ⟨m,hmI⟩
  let M := I.filter fun j => F j = F v
  have hvM : v ∈ M := by simp [M,hv]
  let j := M.min' ⟨v,hvM⟩
  have hjM := Finset.min'_mem M ⟨v,hvM⟩
  have hjI : j ∈ I := (Finset.mem_filter.mp hjM).1
  have hjMax : F j=F v := (Finset.mem_filter.mp hjM).2
  have hmax' : V < F j := hbad.trans_le ((hmax m hmI).trans_eq hjMax.symm)
  have hj' : l < j ∧ j < r := by
    have h := Finset.mem_Icc.mp hjI
    constructor
    · rcases lt_or_eq_of_le h.1 with hlt | he
      · exact hlt
      · rw [← he] at hmax'
        linarith
    · rcases lt_or_eq_of_le h.2 with hlt | he
      · exact hlt
      · rw [he] at hmax'
        linarith
  have hleft : j-1 ∈ I := Finset.mem_Icc.mpr (by omega)
  have hright : j+1 ∈ I := Finset.mem_Icc.mpr (by omega)
  have hleft' : F (j-1) < F j := by
    refine lt_of_le_of_ne ((hmax (j-1) hleft).trans_eq hjMax.symm) ?_
    intro hEq
    have he : j-1 ∈ M := Finset.mem_filter.mpr ⟨hleft,hEq.trans hjMax⟩
    have hjle := Finset.min'_le M (j-1) he
    change j ≤ j-1 at hjle
    omega
  have hright' := (hmax (j+1) hright).trans_eq hjMax.symm
  have hconv' := hconv j (by omega) (by omega)
  linarith only [hleft',hright',hconv']

def costNat (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) (j : ℕ) : ℝ :=
  if h : j ≤ n then -endpointMean n ⟨j,Nat.lt_succ_of_le h⟩ μ b d else 0

theorem costNat_eq (n j : ℕ) (h : j ≤ n) (μ : Measure ℝᵒᵈ) (b d : ℝ) :
    costNat n μ b d j = -endpointMean n ⟨j,Nat.lt_succ_of_le h⟩ μ b d := by
  simp [costNat,h]

theorem costNat_midpoint (n j : ℕ) (hj : 0 < j) (hjn : j < n) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d : ℝ) : 2*costNat n μ b d j ≤ costNat n μ b d (j-1)+costNat n μ b d (j+1) := by
  rw [costNat_eq n j hjn.le,costNat_eq n (j-1) (by omega),costNat_eq n (j+1) (by omega)]
  linarith only [endpointMean_concave n j hj hjn μ hμ b d]

/-- D_T of equation (11.2), indexed by actual finite displacements. -/
def timeBand (n : ℕ) (μ : Measure ℝᵒᵈ) (b d K : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter fun j => costNat n μ b d j ≤ K*timeScale n μ b d

def timeWidth (n : ℕ) (μ : Measure ℝᵒᵈ) (b d K : ℝ) : ℕ :=
  (timeBand n μ b d K).card

theorem mem_timeBand_iff (n : ℕ) (μ : Measure ℝᵒᵈ) (b d K : ℝ) (j : ℕ) :
    j ∈ timeBand n μ b d K ↔ j ≤ n ∧ costNat n μ b d j ≤ K*timeScale n μ b d := by
  classical
  simp [timeBand,Nat.lt_succ_iff]

theorem timeBand_interval (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r)
    (hl : l ∈ timeBand n μ b d K) (hr : r ∈ timeBand n μ b d K) :
    m ∈ timeBand n μ b d K := by
  rw [mem_timeBand_iff] at hl hr ⊢
  exact ⟨hmr.trans hr.1,midpoint_convex_interval (costNat n μ b d) n
    (fun j hj hjn => costNat_midpoint n j hj hjn μ hμ b d) l m r hlm hmr hr.1 _ hl.2 hr.2⟩

theorem band_distance_le_width (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) {l r : ℕ} (hlr : l ≤ r)
    (hl : l ∈ timeBand n μ b d K) (hr : r ∈ timeBand n μ b d K) :
    r-l+1 ≤ timeWidth n μ b d K := by
  have hsub : Finset.Icc l r ⊆ timeBand n μ b d K := by
    intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    exact timeBand_interval n μ hμ b d K h1 h2 hl hr
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  unfold timeWidth
  omega

theorem cost_le_negativeMean (n : ℕ) (y : Fin (n+1)) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d : ℝ) : costNat n μ b d y.val ≤ endpointNegMean n y μ b d := by
  rw [costNat_eq n y.val (Nat.le_of_lt_succ y.isLt)]
  change -(∫ x, endpointScore y x b d ∂Measure.infinitePi (fun _ : Site n => μ)) ≤ _
  rw [← integral_neg]
  exact integral_mono (endpoint_integrable y μ hμ b d).neg (endpoint_neg_integrable y μ hμ b d)
    (fun _ => le_max_right _ _)

/-- Leftmost preferred endpoint of equation (11.2). -/
def preferredY (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) : Fin (n+1) := by
  classical
  let P := (Finset.univ : Finset (Fin (n+1))).filter
    fun y => endpointNegMean n y μ b d = preferredNegMean n μ b d
  have hne : P.Nonempty := by
    obtain ⟨y,hy⟩ := preferredNegMean_attained n μ b d
    exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.symm⟩⟩
  exact P.min' hne

theorem preferredY_spec (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) :
    endpointNegMean n (preferredY n μ b d) μ b d = preferredNegMean n μ b d := by
  classical
  have hp : preferredY n μ b d ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun y => endpointNegMean n y μ b d = preferredNegMean n μ b d) := by
    unfold preferredY
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hp).2

def preferredPos (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) : ℕ :=
  (preferredY n μ b d).val

theorem preferredPos_le (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) : preferredPos n μ b d ≤ n :=
  Nat.le_of_lt_succ (preferredY n μ b d).isLt

theorem preferredPos_zero (μ : Measure ℝᵒᵈ) (b d : ℝ) : preferredPos 0 μ b d = 0 :=
  Nat.eq_zero_of_le_zero (preferredPos_le 0 μ b d)

/-- Any sum of two preferred displacements is in D_T for K≥3. -/
theorem two_preferred_in_band (m n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 3 ≤ K) :
    preferredPos m μ b d+preferredPos n μ b d ∈ timeBand (m+n) μ b d K := by
  let y := preferredY m μ b d
  let z := preferredY n μ b d
  have h := endpointNegMean_add_le m n y z μ hμ b d
  have h1 := preferred_le_timeScale_sub (m+n) m (by omega) μ b d
  have h2 := preferred_le_timeScale_sub (m+n) n (by omega) μ b d
  have ha := timeScale_ge_one (m+n) μ b d
  have he1 := preferredY_spec m μ b d
  have he2 := preferredY_spec n μ b d
  have hc := cost_le_negativeMean (m+n) (⟨y.val+z.val,by omega⟩ : Fin (m+n+1)) μ hμ b d
  rw [mem_timeBand_iff]
  refine ⟨by dsimp [preferredPos,y,z]; have := preferredPos_le m μ b d; have := preferredPos_le n μ b d; omega,?_⟩
  change costNat (m+n) μ b d (y.val+z.val) ≤ K*timeScale (m+n) μ b d
  have hh : 3*timeScale (m+n) μ b d ≤ K*timeScale (m+n) μ b d :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  nlinarith only [h,h1,h2,ha,he1,he2,hc,hh]

theorem three_preferred_in_band (l m n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 3 ≤ K) :
    preferredPos l μ b d+preferredPos m μ b d+preferredPos n μ b d ∈ timeBand (l+m+n) μ b d K := by
  let y := preferredY l μ b d
  let z := preferredY m μ b d
  let w := preferredY n μ b d
  let yz : Fin (l+m+1) := ⟨y.val+z.val,by omega⟩
  have h := endpointNegMean_add_le l m y z μ hμ b d
  have h' := endpointNegMean_add_le (l+m) n yz w μ hμ b d
  have h1 := preferred_le_timeScale_sub (l+m+n) l (by omega) μ b d
  have h2 := preferred_le_timeScale_sub (l+m+n) m (by omega) μ b d
  have h3 := preferred_le_timeScale_sub (l+m+n) n (by omega) μ b d
  have ha := timeScale_ge_one (l+m+n) μ b d
  have he1 := preferredY_spec l μ b d
  have he2 := preferredY_spec m μ b d
  have he3 := preferredY_spec n μ b d
  have hc := cost_le_negativeMean (l+m+n) (⟨yz.val+w.val,by omega⟩ : Fin (l+m+n+1)) μ hμ b d
  rw [mem_timeBand_iff]
  refine ⟨by have := preferredPos_le l μ b d; have := preferredPos_le m μ b d; have := preferredPos_le n μ b d; omega,?_⟩
  change costNat (l+m+n) μ b d (y.val+z.val+w.val) ≤ K*timeScale (l+m+n) μ b d
  have hh : 3*timeScale (l+m+n) μ b d ≤ K*timeScale (l+m+n) μ b d :=
    mul_le_mul_of_nonneg_right hK (by linarith)
  change endpointNegMean (l+m) yz μ b d ≤ _ at h
  change costNat (l+m+n) μ b d (y.val+z.val+w.val) ≤ _ at hc
  nlinarith only [h,h',h1,h2,h3,ha,he1,he2,he3,hc,hh]

/-- Actual finite LPP c_{l+m}-c_l-c_m is controlled by the common width W_T
whenever l+m≤T. This is the deterministic substep in §13.1. -/
theorem preferred_add_defect (T l m : ℕ) (hlm : l+m ≤ T) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K : ℝ) (hK : 3 ≤ K) :
    |(preferredPos (l+m) μ b d:ℝ) - (preferredPos l μ b d:ℝ) - (preferredPos m μ b d:ℝ)| ≤
      (timeWidth T μ b d K:ℝ) := by
  let r := T-(l+m)
  have hT : l+m+r=T := by omega
  have h₁ := two_preferred_in_band (l+m) r μ hμ b d K hK
  have h₂ := three_preferred_in_band l m r μ hμ b d K hK
  rw [hT] at h₁ h₂
  let U := preferredPos (l+m) μ b d+preferredPos r μ b d
  let V := preferredPos l μ b d+preferredPos m μ b d+preferredPos r μ b d
  change U ∈ timeBand T μ b d K at h₁
  change V ∈ timeBand T μ b d K at h₂
  have hdist : |(U:ℝ)-(V:ℝ)| ≤ (timeWidth T μ b d K:ℝ) := by
    rcases le_total U V with h | h
    · have hh := band_distance_le_width T μ hμ b d K h h₁ h₂
      have hUV : (U:ℝ) ≤ (V:ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (sub_nonpos.mpr hUV)]
      have hcast : ((V-U:ℕ):ℝ)+1 ≤ (timeWidth T μ b d K:ℝ) := by exact_mod_cast hh
      rw [Nat.cast_sub h] at hcast
      linarith
    · have hh := band_distance_le_width T μ hμ b d K h h₂ h₁
      have hVU : (V:ℝ) ≤ (U:ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (sub_nonneg.mpr hVU)]
      have hcast : ((U-V:ℕ):ℝ)+1 ≤ (timeWidth T μ b d K:ℝ) := by exact_mod_cast hh
      rw [Nat.cast_sub h] at hcast
      linarith
  have he : ((U:ℝ)-(V:ℝ)) =
      (preferredPos (l+m) μ b d:ℝ) - (preferredPos l μ b d:ℝ) - (preferredPos m μ b d:ℝ) := by
    unfold U V
    push_cast
    ring
  rwa [he] at hdist

#print axioms timeBand_interval
#print axioms preferred_add_defect
end KpzJumpAudit.FiniteLPP
