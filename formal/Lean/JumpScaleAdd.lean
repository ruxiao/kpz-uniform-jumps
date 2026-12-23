import JumpScaleDef

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem endpointNegMean_add_le (m n : ℕ) (y : Fin (m+1)) (z : Fin (n+1))
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1) (b d : ℝ) :
    endpointNegMean (m+n) ⟨y.val+z.val,by omega⟩ μ b d ≤
      endpointNegMean m y μ b d + endpointNegMean n z μ b d := by
  let N := m+n
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let fp (x : Site N → ℝᵒᵈ) (v : Site m) := x (translateSite N 0 0 m (by omega) (by omega) v)
  let fq (x : Site N → ℝᵒᵈ) (v : Site n) := x (translateSite N m y.val n (by omega) (by omega) v)
  have hp : MeasurePreserving fp M (Measure.infinitePi (fun _ : Site m => μ)) :=
    translated_law μ N 0 0 m (by omega) (by omega)
  have hq : MeasurePreserving fq M (Measure.infinitePi (fun _ : Site n => μ)) :=
    translated_law μ N m y.val n (by omega) (by omega)
  let F (x : Site N → ℝᵒᵈ) := max 0 (-endpointScore y (fp x) b d)
  let G (x : Site N → ℝᵒᵈ) := max 0 (-endpointScore z (fq x) b d)
  let e : Fin (N+1) := ⟨y.val+z.val,by omega⟩
  let U (x : Site N → ℝᵒᵈ) := max 0 (-endpointScore e x b d)
  have hF : Integrable F M := hp.integrable_comp_of_integrable (endpoint_neg_integrable y μ hμ b d)
  have hG : Integrable G M := hq.integrable_comp_of_integrable (endpoint_neg_integrable z μ hμ b d)
  have hU : Integrable U M := endpoint_neg_integrable e μ hμ b d
  have hpoint (x : Site N → ℝᵒᵈ) : U x ≤ F x + G x := by
    have h := concat_endpoint_ge m n y z x b d
    change max 0 (-endpointScore e x b d) ≤ max 0 (-endpointScore y (fp x) b d) +
      max 0 (-endpointScore z (fq x) b d)
    refine max_le (add_nonneg (le_max_left ..) (le_max_left ..)) ?_
    linarith only [h,le_max_right (0:ℝ) (-endpointScore y (fp x) b d),
      le_max_right (0:ℝ) (-endpointScore z (fq x) b d)]
  have hh : (∫ x, U x ∂M) ≤ ∫ x, F x + G x ∂M := integral_mono hU (hF.add hG) hpoint
  rw [integral_add hF hG] at hh
  have heF : (∫ x, F x ∂M) = endpointNegMean m y μ b d := by
    have hm : Measurable (fun x : Site m → ℝᵒᵈ => max 0 (-endpointScore y x b d)) := measurable_const.max (endpoint_score_measurable y b d).neg
    have h := integral_map_of_stronglyMeasurable (μ := M) hp.measurable hm.stronglyMeasurable
    rw [hp.map_eq] at h
    exact h.symm
  have heG : (∫ x, G x ∂M) = endpointNegMean n z μ b d := by
    have hm : Measurable (fun x : Site n → ℝᵒᵈ => max 0 (-endpointScore z x b d)) := measurable_const.max (endpoint_score_measurable z b d).neg
    have h := integral_map_of_stronglyMeasurable (μ := M) hq.measurable hm.stronglyMeasurable
    rw [hq.map_eq] at h
    exact h.symm
  rw [heF,heG] at hh
  exact hh

theorem preferredNegMean_le_endpoint (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) (y : Fin (n+1)) :
    preferredNegMean n μ b d ≤ endpointNegMean n y μ b d :=
  Finset.inf'_le (s := Finset.univ) (fun e => endpointNegMean n e μ b d) (Finset.mem_univ y)

theorem preferredNegMean_subadditive (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d : ℝ) (m n : ℕ) :
    preferredNegMean (m+n) μ b d ≤ preferredNegMean m μ b d + preferredNegMean n μ b d := by
  obtain ⟨y,hy⟩ := preferredNegMean_attained m μ b d
  obtain ⟨z,hz⟩ := preferredNegMean_attained n μ b d
  rw [hy,hz]
  exact (preferredNegMean_le_endpoint (m+n) μ b d ⟨y.val+z.val,by omega⟩).trans
    (endpointNegMean_add_le m n y z μ hμ b d)

theorem preferred_le_timeScale_sub (N h : ℕ) (hh : h ≤ N)
    (μ : Measure ℝᵒᵈ) (b d : ℝ) : preferredNegMean h μ b d ≤ timeScale N μ b d-1 := by
  unfold timeScale
  have he := Finset.le_sup' (s := (Finset.univ : Finset (Fin (N+1))))
    (fun j => preferredNegMean j.val μ b d) (Finset.mem_univ (⟨h,Nat.lt_succ_of_le hh⟩ : Fin (N+1)))
  linarith only [he]

theorem timeScale_attained (N : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) :
    ∃ h ≤ N, timeScale N μ b d = 1+preferredNegMean h μ b d := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup'
    (⟨0,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (N+1))).Nonempty)
    (fun j => preferredNegMean j.val μ b d)
  exact ⟨j.val,Nat.le_of_lt_succ j.isLt,congrArg (fun x : ℝ => 1+x) hj⟩

theorem timeScale_mono (μ : Measure ℝᵒᵈ) (b d : ℝ) : Monotone (fun n => timeScale n μ b d) := by
  intro m n hmn
  obtain ⟨h,hh,he⟩ := timeScale_attained m μ b d
  have h := preferred_le_timeScale_sub n h (hh.trans hmn) μ b d
  linarith only [he,h]

/-- A_{m+n}≤A_m+A_n−1, exactly for the actual finite antidiagonal
running scale with its added 1. -/
theorem timeScale_subadditive (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d : ℝ) (m n : ℕ) :
    timeScale (m+n) μ b d ≤ timeScale m μ b d + timeScale n μ b d - 1 := by
  obtain ⟨h,hh,he⟩ := timeScale_attained (m+n) μ b d
  let i := min m h
  let j := h-i
  have hi : i ≤ m := min_le_left ..
  have hj : j ≤ n := by dsimp [j,i];omega
  have hij : i+j=h := by dsimp [i,j];omega
  have hsub := preferredNegMean_subadditive μ hμ b d i j
  rw [hij] at hsub
  have h1 := preferred_le_timeScale_sub m i hi μ b d
  have h2 := preferred_le_timeScale_sub n j hj μ b d
  linarith only [he,hsub,h1,h2]

#print axioms timeScale_subadditive
#print axioms timeScale_mono
end KpzJumpAudit.FiniteLPP
