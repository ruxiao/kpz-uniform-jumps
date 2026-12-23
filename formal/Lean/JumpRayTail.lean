import JumpDirectionalGap
import LPP.Directional.EntranceRay
import LPP.Directional.BarrierTail

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Filter Topology Set Real LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
open scoped ENNReal
namespace KpzJumpAudit

/-- Uniform bound for the centered increment to all sites on one
antidiagonal using just two maximal line processes. -/
theorem centered_endpointAt_bound (p q : ℝ) (a : Site) (n : ℕ) (i : Fin (n+1)) (s : State) :
    |centered p q a (endpointAt a n i) s| ≤
      centeredMax p q a (0,1) n s +
      centeredMax p q (a+(0,(n:ℤ))) (1,-1) n s := by
  let y : Site := a+(0,(n:ℤ))
  have hi : i.val≤n := by omega
  have he : endpointAt a n i=y+(i.val:ℤ) • ((1,-1):Site) := by
    apply Prod.ext
    · simp [endpointAt,y]
    · simp [endpointAt,y,Int.natCast_sub hi]
      ring
  have h1 : |centered p q a y s|≤centeredMax p q a (0,1) n s := by
    have H := le_centeredMax p q a (0,1) (k:=n) (i:=(n:ℤ)) (by simp) s
    simpa [y] using H
  have h2 : |centered p q y (endpointAt a n i) s|≤centeredMax p q y (1,-1) n s := by
    rw [he]
    apply le_centeredMax
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ i.val)]
    exact_mod_cast hi
  have hsum := abs_add_le (centered p q a y s) (centered p q y (endpointAt a n i) s)
  rw [centered_add p q s a y (endpointAt a n i)] at hsum
  exact hsum.trans (add_le_add h1 h2)

theorem max_linear_tail {ν : ProbabilityMeasure State} (p q C δ : ℝ)
    (hC : 0<C) (hδ : 0<δ) (n : ℕ) (hn : 0<n) (a u : Site)
    (hm : ∀ r : ℝ,1≤r → eLpNorm (centeredMax p q a u n) (ENNReal.ofReal r) (ν : Measure State)≤
      ENNReal.ofReal (C*r*√(n:ℝ))) :
    (ν : Measure State).real {s | δ*n/4 < centeredMax p q a u n s} ≤
      exp (1-δ/(4*C*exp 1)*√(n:ℝ)) := by
  let r := δ/(4*C*exp 1)*√(n:ℝ)
  have ht : 0<δ*(n:ℝ)/4 := by positivity
  have H := probability_le_of_eLpNorm (μ:=ν) (f:=centeredMax p q a u n) (r:=r) ht ?_
  · exact H
  · intro hr
    refine (hm r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold r
    rw [show C*(δ/(4*C*exp 1)*√(n:ℝ))*√(n:ℝ)=δ*(n:ℝ)/(4*exp 1) by
      have he : exp (1:ℝ)≠0 := (exp_pos _).ne'
      field_simp
      nlinarith only [Real.sq_sqrt (by positivity : (0:ℝ)≤n)]]
    rw [Real.exp_neg]
    ring_nf
    exact le_rfl

/-- A deviation from the exact finite mean at one fixed endpoint,
pulled to the stationary state by its genuine iid weight marginal. -/
theorem endpoint_passage_tail {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν)
    (a : Site) (n : ℕ) (hn : 0<n) (i : Fin (n+1)) (δ : ℝ) (hδ : 0<δ) :
    let h := endpointAt_reachable a n i
    (ν : Measure State).real {s | δ*n/4 < |passage (weights s) h-meanPassage μ h|} ≤
      2*exp (-(δ^2/8)*(n:ℝ)) := by
  let h := endpointAt_reachable a n i
  let E := {ω | δ*(n:ℝ)/4 < |passage ω h-meanPassage μ h|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((continuous_abs.measurable).comp ((measurable_passage h).sub measurable_const))
  change (ν : Measure State).real (weights ⁻¹' E)≤_
  rw [(hν.weights_preserving rfl).measureReal_preimage hE.nullMeasurableSet]
  have hl : layer a<layer (endpointAt a n i) := by rw [endpointAt_layer];omega
  have H := passage_tail hμ h hl (t:=δ*(n:ℝ)/4) (by positivity)
  rw [endpointAt_layer,show layer a+n-layer a=(n:ℤ) by ring,Int.cast_natCast] at H
  have hnr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : -2*(δ*(n:ℝ)/4)^2/(n:ℝ)=-(δ^2/8)*(n:ℝ) := by field_simp;ring
  rw [he] at H
  change (iid μ) E≤_ at H
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) H

def rayWrong (a : Site) (n : ℕ) (S : Set ℝ) : Set State :=
  {s | (((ray s a n).1-a.1:ℤ):ℝ)/(n:ℝ)∈S}

theorem rayWrong_measurable (a : Site) (n : ℕ) (S : Set ℝ) (hS : MeasurableSet S) :
    MeasurableSet (rayWrong a n S) := by
  apply hS.preimage
  have H := (measurable_of_countable (fun z : Site => ((z.1-a.1:ℤ):ℝ)/(n:ℝ))).comp (measurable_ray a n)
  exact H

/-- Quantitative probability that the true recovering ray has an
endpoint whose relative slope lies in a fixed positive-gap region.
No random-endpoint concentration hypothesis is used. -/
theorem actual_ray_wrong_tail {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν)
    (S : Set ℝ) (p C δ : ℝ) (hC : 0<C) (hδ : 0<δ)
    (hgap : ∀ v∈S, δ≤planeDeficit μ p v)
    (hm : ∀ (x u : Site),u=(1,0)∨u=(0,1)∨u=(1,-1) → ∀ r:ℝ,1≤r→∀ n:ℕ,
      eLpNorm (centeredMax p (price μ p) x u n) (ENNReal.ofReal r) (ν : Measure State)≤
        ENNReal.ofReal (C*r*√(n:ℝ)))
    (a : Site) (n : ℕ) (hn : 0<n) :
    (ν : Measure State).real (rayWrong a n S) ≤
      2*exp (1-δ/(4*C*exp 1)*√(n:ℝ))+
      2*(n+1:ℝ)*exp (-(δ^2/8)*(n:ℝ)) := by
  let q := price μ p
  let T := δ*(n:ℝ)/4
  let X := centeredMax p q a (0,1) n
  let Y := centeredMax p q (a+(0,(n:ℤ))) (1,-1) n
  let E := {s | T<X s}
  let H := {s | T<Y s}
  let G (i : Fin (n+1)) := {s | T < |passage (weights s) (endpointAt_reachable a n i)-
     meanPassage μ (endpointAt_reachable a n i)|}
  have hsub : (ν : Measure State).real (rayWrong a n S)≤
      (ν : Measure State).real (E∪(H∪⋃ i,G i)) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hν.localRule] with s hs
    intro hbad
    have hrec := recovering_ray hs a
    obtain ⟨i,hi⟩ := endpointAt_eq_of_reachable a (ray s a n) n (ray_prefix hs a n).choose.le
      (by rw [recovering_layer hrec];simp [ray];ring)
    have hf : (((ray s a n).1-a.1:ℤ):ℝ)/(n:ℝ)=(i.val:ℝ)/n := by
      rw [hi];simp [endpointAt]
    change (((ray s a n).1-a.1:ℤ):ℝ)/(n:ℝ)∈S at hbad
    rw [hf] at hbad
    have hG := hgap _ hbad
    have hmean := mean_endpointAt_le μ hμ a n hn i
    have hplane : meanPassage μ (endpointAt_reachable a n i)≤
        p*(i.val:ℝ)+q*((n-i.val:ℕ):ℝ)-δ*n := by
      have hnr : 0<(n:ℝ) := by exact_mod_cast hn
      have hin : i.val≤n := by omega
      unfold planeDeficit LPP.Shape.slope at hG
      have hh := mul_le_mul_of_nonneg_right hG hnr.le
      rw [show (q+(p-q)*((i.val:ℝ)/n)-simplex μ ((i.val:ℝ)/n))*(n:ℝ)=
        (p-q)*i.val+q*n-(n:ℝ)*simplex μ ((i.val:ℝ)/n) by field_simp;ring] at hh
      rw [Nat.cast_sub hin]
      linarith only [hh,hmean]
    have hpass : passage (weights s) (endpointAt_reachable a n i)=increment s a (endpointAt a n i) := by
      obtain ⟨h,he⟩ := ray_segment hs a 0 n
      change passage (weights s) h = _ at he
      simp only [Nat.add_zero] at he
      have he0 : ray s a 0=a := rfl
      have H : passageTo (weights s) (ray s a 0) (ray s a n)=increment s (ray s a 0) (ray s a n) := by
        have h' : ray s a 0≤ray s a n := by simpa only [Nat.add_zero] using h
        rw [passageTo,dite_eq_left h']
        exact he
      rw [he0,hi,passageTo,dite_eq_left (endpointAt_reachable a n i)] at H
      exact H
    have hcenter := centered_endpointAt_bound p q a n i s
    by_contra! hnot
    have hE : X s≤T := le_of_not_gt (fun h=>hnot (Or.inl h))
    have hH : Y s≤T := le_of_not_gt (fun h=>hnot (Or.inr (Or.inl h)))
    have hGi : |passage (weights s) (endpointAt_reachable a n i)-
      meanPassage μ (endpointAt_reachable a n i)|≤T := by
      apply le_of_not_gt
      intro h
      exact hnot (Or.inr (Or.inr (mem_iUnion.mpr ⟨i,h⟩)))
    have hcenter' : |increment s a (endpointAt a n i)-(p*(i.val:ℝ)+q*((n-i.val:ℕ):ℝ))|≤X s+Y s := by
      simpa only [centered,endpointAt,Prod.fst_add,Prod.snd_add,add_sub_cancel_left,Int.cast_natCast] using hcenter
    have h1 := (abs_le.mp hcenter').1
    have h2 := (abs_le.mp hGi).2
    rw [hpass] at h2
    unfold T at hE hH h1 h2
    nlinarith only [hE,hH,h1,h2,hplane,mul_pos hδ (by exact_mod_cast hn : (0:ℝ)<n)]
  have hX := max_linear_tail p q C δ hC hδ n hn a (0,1) (fun r hr=>hm a (0,1) (Or.inr (Or.inl rfl)) r hr n)
  have hY := max_linear_tail p q C δ hC hδ n hn (a+(0,(n:ℤ))) (1,-1)
    (fun r hr=>hm _ (1,-1) (Or.inr (Or.inr rfl)) r hr n)
  have hsum : (ν : Measure State).real (⋃ i,G i)≤2*(n+1:ℝ)*exp (-(δ^2/8)*(n:ℝ)) := by
    refine (measureReal_iUnion_fintype_le G).trans ?_
    have HH := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => endpoint_passage_tail μ hμ hν a n hn i δ hδ)
    simpa [G,T,mul_comm,mul_left_comm,mul_assoc] using HH
  calc
    _ ≤ (ν : Measure State).real (E∪(H∪⋃ i,G i)) := hsub
    _ ≤ (ν : Measure State).real E + (ν : Measure State).real (H∪⋃ i,G i) := measureReal_union_le _ _
    _ ≤ (ν : Measure State).real E + ((ν : Measure State).real H + (ν : Measure State).real (⋃ i,G i)) :=
      add_le_add_right (measureReal_union_le _ _) _
    _ ≤ _ := by
      change (ν : Measure State).real E≤_ at hX
      change (ν : Measure State).real H≤_ at hY
      linarith only [hX,hY,hsum]

#print axioms actual_ray_wrong_tail
end KpzJumpAudit
