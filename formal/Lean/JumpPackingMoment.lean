import JumpAncestorTailExpectation

noncomputable section
open Classical MeasureTheory Set Finset
namespace KpzJumpAudit
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Deterministic block domination of an integer count. No stochastic
independence is used, and the finite cap can depend arbitrarily on n. -/
theorem packing_block_domination (p : ℕ) (D L M : ℕ) (hL : 0<L) (hD : D≤M) :
    (D:ℝ)^p≤(L:ℝ)^(10*p)+∑ j∈Finset.Icc L M,
      if j^10≤D then ((j+1:ℕ):ℝ)^(10*p) else 0 := by
  by_cases hsmall : D<L^10
  · have hsum : 0≤∑ j∈Finset.Icc L M,if j^10≤D then ((j+1:ℕ):ℝ)^(10*p) else 0 :=
      Finset.sum_nonneg fun j hj=>by split <;> positivity
    exact (show (D:ℝ)^p≤(L:ℝ)^(10*p) by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsmall.le) _).trans (le_add_of_nonneg_right hsum)
  · have hbig : L^10≤D := le_of_not_gt hsmall
    have hLM : L≤M := by
      have H : L≤L^10 := by simpa using Nat.pow_le_pow_right (by omega : 0<L) (by omega : 1≤10)
      exact H.trans (hbig.trans hD)
    let S := (Finset.Icc L M).filter fun k=>k^10≤D
    have hne : S.Nonempty := ⟨L,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hLM⟩,hbig⟩⟩
    let j := S.max' hne
    have hj := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have hj' := Finset.mem_Icc.mp hj.1
    have hnext : D≤(j+1)^10 := by
      by_contra! hh
      by_cases hM : j=M
      · have H : M+1≤(M+1)^10 := by simpa using Nat.pow_le_pow_right (by omega : 0<M+1) (by omega : 1≤10)
        rw [hM] at hh
        omega
      · have hm : j+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hh.le⟩
        have H := Finset.le_max' S (j+1) hm
        omega
    have hsingle : ((j+1:ℕ):ℝ)^(10*p)≤
        ∑ j∈Finset.Icc L M,if j^10≤D then ((j+1:ℕ):ℝ)^(10*p) else 0 := by
      have H := Finset.single_le_sum (f:=fun j=>if j^10≤D then ((j+1:ℕ):ℝ)^(10*p) else 0)
        (fun j hj=>by split <;> positivity) hj.1
      simpa [hj.2] using H
    exact (show (D:ℝ)^p≤((j+1:ℕ):ℝ)^(10*p) by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnext) _).trans
      (hsingle.trans (le_add_of_nonneg_left (by positivity)))

/-- A uniform l^-12 bound on P(D≥l^10) yields a uniform expectation
by the convergent reciprocal-square series. -/
theorem bounded_packing_moment (p : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω→ℕ) (hD : Measurable D) (M L : ℕ) (hL : 0<L)
    (hmax : ∀ s,D s≤M) (K : ℝ) (hK : 0≤K)
    (hTail : ∀ j≥L,μ.real {s | j^10≤D s}≤K/(j:ℝ)^(10*p+2)) :
    (∫ s,(D s:ℝ)^p ∂μ)≤(L:ℝ)^(10*p)+(2:ℝ)^(10*p)*K*(∑' j : ℕ,((j:ℝ)^2)⁻¹) := by
  let E (j : ℕ) := {s | j^10≤D s}
  let f (j : ℕ) := (E j).indicator (fun _ : Ω=>((j+1:ℕ):ℝ)^(10*p))
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_le measurable_const hD
  have hf (j : ℕ) : Integrable (f j) μ := (integrable_const _).indicator (hE j)
  have hDr : Integrable (fun s=>(D s:ℝ)^p) μ := by
    refine Integrable.mono' (integrable_const ((M:ℝ)^p)) ((measurable_of_countable (fun j : ℕ=>(j:ℝ)^p)).comp hD).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun s=>by
      change ‖(D s:ℝ)^p‖≤(M:ℝ)^p
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmax s) _
  have hmono : ∀ s,(D s:ℝ)^p≤(L:ℝ)^(10*p)+∑ j∈Finset.Icc L M,f j s := by
    intro s
    have H := packing_block_domination p (D s) L M hL (hmax s)
    convert H using 1
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j^10≤D s
    · have h' : s∈E j := h
      simp [f,h,h']
    · have h' : s∉E j := h
      simp [f,h,h']
  have h := integral_mono hDr ((integrable_const _).add (integrable_finsetSum _ (fun j _=>hf j))) hmono
  change (∫ s,(D s:ℝ)^p ∂μ)≤∫ s,(L:ℝ)^(10*p)+∑ j∈Finset.Icc L M,f j s ∂μ at h
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _=>hf j)),
      integral_finsetSum _ (fun j _=>hf j)] at h
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
  have hterm (j : ℕ) (hj : j∈Finset.Icc L M) : (∫ s,f j s ∂μ)≤(2:ℝ)^(10*p)*K*((j:ℝ)^2)⁻¹ := by
    have hjL := (Finset.mem_Icc.mp hj).1
    have hj1 : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
    have hj0 : (0:ℝ)<j := by linarith
    have hT := hTail j hjL
    change μ.real (E j)≤K/(j:ℝ)^(10*p+2) at hT
    change (∫ s,(E j).indicator (fun _ : Ω=>((j+1:ℕ):ℝ)^(10*p)) s ∂μ)≤_
    rw [integral_indicator_const _ (hE j),smul_eq_mul]
    have hPow : ((j+1:ℕ):ℝ)^(10*p)≤(2:ℝ)^(10*p)*(j:ℝ)^(10*p) := by
      push_cast
      calc
        _≤(2*(j:ℝ))^(10*p) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _=_ := by rw [mul_pow]
    exact (mul_le_mul hT hPow (by positivity) (by positivity)).trans_eq (by rw [pow_add]; field_simp <;> ring)
  have hs : Summable (fun j : ℕ=>((j:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hsum : ∑ j∈Finset.Icc L M,((j:ℝ)^2)⁻¹≤∑' j : ℕ,((j:ℝ)^2)⁻¹ :=
    hs.sum_le_tsum _ (fun _ _=>by positivity)
  refine h.trans (add_le_add le_rfl ?_)
  calc
    _≤∑ j∈Finset.Icc L M,(2:ℝ)^(10*p)*K*((j:ℝ)^2)⁻¹ := Finset.sum_le_sum hterm
    _=(2:ℝ)^(10*p)*K*∑ j∈Finset.Icc L M,((j:ℝ)^2)⁻¹ := by rw [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left hsum (by positivity)

#print axioms packing_block_domination
#print axioms bounded_packing_moment
end KpzJumpAudit
