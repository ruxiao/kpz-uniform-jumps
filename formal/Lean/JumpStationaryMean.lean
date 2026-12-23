import JumpFreeMean
import JumpScaleDef
import LPP.Directional.Proposition
import LPP.Directional.LocationMoment
import LPP.Stationary.Recovery
import LPP.Model.Uniform

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP
open LPP.Stationary LPP.Directional LPP.Shape

/-- Arrival coordinates reflected to the usual north/east departure LPP
coordinates of the stationary cocycle. -/
def reversedSite {n : ℕ} (v : Site n) : LPP.Site :=
  (-(v.2.val:ℤ),(v.2.val:ℤ)-(v.1.val:ℤ))

theorem reversedSite_injective {n : ℕ} : Function.Injective (reversedSite (n := n)) := by
  intro a b he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change -(a.2.val:ℤ) = -(b.2.val:ℤ) at h1
  change (a.2.val:ℤ)-(a.1.val:ℤ) = (b.2.val:ℤ)-(b.1.val:ℤ) at h2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def fromStationary (n : ℕ) (s : State) (v : Site n) : ℝᵒᵈ :=
  OrderDual.toDual (weights s (reversedSite v))

theorem stationary_site_law (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} (hν : RecoveringLaw (LPP.Stationary.iidLaw μ) ν) :
    MeasurePreserving (fromStationary n) (ν : Measure State)
      (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))) := by
  have h : MeasurePreserving (fun (ω : LPP.Site → ℝ) (v : Site n) => ω (reversedSite v))
      (LPP.iid μ) (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj reversedSite_injective⟩
  exact h.comp (hν.weights_preserving rfl)

theorem reversed_start {n : ℕ} {y : Fin (n+1)} (p : Path n y) :
    reversedSite (vertex p 0) = 0 := by
  have hv := vertex_start_x p
  simp [reversedSite,hv,vertex,time,p.property.1]

theorem reversed_step {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) (hi : i < n) :
    LPP.Step (reversedSite (vertex p (i+1))) (reversedSite (vertex p i)) := by
  obtain ⟨h₀,h₁⟩ := vertex_step p i hi
  have ht₀ : (vertex p i).1.val = i := layer_vertex p i hi.le
  have ht₁ : (vertex p (i+1)).1.val = i+1 := layer_vertex p (i+1) (Nat.succ_le_of_lt hi)
  rcases Nat.eq_or_lt_of_le h₀ with he | hlt
  · right
    apply Prod.ext <;> simp [LPP.north,reversedSite,ht₀,ht₁,he] <;> omega
  · have he : (vertex p (i+1)).2.val = (vertex p i).2.val+1 := by omega
    left
    apply Prod.ext <;> simp [LPP.east,reversedSite,ht₀,ht₁,he] <;> omega

theorem raw_arrivals_le_increment {n : ℕ} {y : Fin (n+1)} (p : Path n y) (s : State)
    (h : ∀ v, Update v s) (i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ Finset.range i, weights s (reversedSite (vertex p (j+1)))) ≤
      increment s (reversedSite (vertex p i)) 0 := by
  induction i with
  | zero => simp [reversed_start p,increment]
  | succ i ih =>
    have hi' : i < n := Nat.lt_of_succ_le hi
    have hle := ih hi'.le
    have hstep := step_le (h (reversedSite (vertex p (i+1)))) (reversed_step p i hi')
    rw [Finset.sum_range_succ]
    linarith only [hle,hstep,increment_add s (reversedSite (vertex p (i+1))) (reversedSite (vertex p i)) 0]

theorem centered_arrivals_le_increment {n : ℕ} {y : Fin (n+1)} (p : Path n y) (s : State)
    (h : ∀ v, Update v s) (a b : ℝ) :
    prefixScore (fromStationary n s) b (a-b) p n ≤
      centered a b (reversedSite (vertex p n)) 0 s := by
  have hraw := raw_arrivals_le_increment p s h n le_rfl
  rw [prefix_plane (fromStationary n s) b (a-b) p n le_rfl]
  unfold centered
  have ht : (vertex p n).1.val = n := layer_vertex p n le_rfl
  change (∑ j ∈ Finset.range n, weights s (reversedSite (vertex p (j+1)))) -
      b*(n:ℝ) - (a-b)*(vertex p n).2.val ≤ _
  simp [reversedSite,ht] at hraw ⊢
  linarith only [hraw]

/-- The centered free maximum is bounded by the stationary intercept
plus the spatial oscillation on the terminal antidiagonal. -/
theorem freeScore_stationary_bound (n : ℕ) (s : State) (h : ∀ v, Update v s) (a b : ℝ) :
    freeScore n (fromStationary n s) b (a-b) ≤
      centered a b (0,-(n:ℤ)) 0 s + centeredMax a b (0,-(n:ℤ)) (1,-1) n s := by
  obtain ⟨y,hy⟩ := freeScore_attained n (fromStationary n s) b (a-b)
  obtain ⟨p,hp⟩ := endpointScore_attained y (fromStationary n s) b (a-b)
  rw [hy,hp]
  have hc := centered_arrivals_le_increment p s h a b
  let z := reversedSite (vertex p n)
  have hpos : (vertex p n).2.val ≤ n := vertex_x_le_time p n le_rfl
  have he : z = (0,-(n:ℤ)) + (-( (vertex p n).2.val:ℤ)) • ((1:ℤ),(-1:ℤ)) := by
    have ht : (vertex p n).1.val = n := layer_vertex p n le_rfl
    apply Prod.ext <;> simp [z,reversedSite,ht,Prod.smul_mk,smul_eq_mul] <;> ring
  have hosc := le_centeredMax a b (0,-(n:ℤ)) (1,-1)
    (k := n) (i := -((vertex p n).2.val:ℤ)) (by simp;omega) s
  rw [← he] at hosc
  have hsum := centered_add a b s (0,-(n:ℤ)) z 0
  have habs := neg_le_abs (centered a b (0,-(n:ℤ)) z s)
  change prefixScore (fromStationary n s) b (a-b) p n ≤ _
  change prefixScore (fromStationary n s) b (a-b) p n ≤ centered a b z 0 s at hc
  linarith only [hc,hsum,hosc,habs]

/-- Stationary recovery now supplies the O(sqrt(n)) bound on the free
mean. No bounded-differences estimate or curvature condition is used. -/
theorem freeMean_stationary_sqrt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (a : ℝ) (ha : (∫ x,x ∂μ) < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      freeMean n (μ : Measure ℝᵒᵈ) (price μ a) (a-price μ a) ≤ C * Real.sqrt n := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := by exact inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨C,hC,hfield⟩ := directional_field hμ ha le_rfl
  obtain ⟨ν,hB,hν,_,hi,he,_,_,_,hmax⟩ := hfield a (by simp)
  let b := price μ a
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ), 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1 := by
    change ∀ᵐ w ∂μ, w ∈ Icc (0:ℝ) 1
    rw [← hμ.support]
    exact Measure.support_mem_ae
  refine ⟨2*C,by positivity,?_⟩
  intro n
  let z : LPP.Site := (0,-(n:ℤ))
  let U := centered a b z 0
  let V := centeredMax a b z (1,-1) n
  let W := fun s => freeScore n (fromStationary n s) b (a-b)
  have h2 : eLpNorm V 2 (ν : Measure State) ≤ ENNReal.ofReal (2*C*Real.sqrt n) := by
    have hh := hmax z (1,-1) (Or.inr (Or.inr rfl)) 2 (by norm_num) n
    simpa [V,b,mul_comm C 2] using hh
  have hmV : Measurable V := measurable_centeredMax a b z (1,-1) n
  have hLp : MemLp V 2 (ν : Measure State) := h2.trans_lt ENNReal.ofReal_lt_top
  have hiV : Integrable V (ν : Measure State) := hLp.integrable (by norm_num)
  have hiU : Integrable U (ν : Measure State) := integrable_centered hi a b z 0
  have hU : ∫ s, U s ∂(ν : Measure State) = 0 := integral_centered hi he z 0
  have hV : ∫ s, V s ∂(ν : Measure State) ≤ 2*C*Real.sqrt n := by
    have habs : (fun s => |V s|) = V := funext fun s => abs_of_nonneg (centeredMax_nonneg a b z (1,-1) n s)
    have hh := integral_abs_le_of_eLpNorm_two hmV (by positivity : 0 ≤ 2*C*Real.sqrt n) h2
    rwa [habs] at hh
  have hpres := stationary_site_law n μ hν
  have hiW : Integrable W (ν : Measure State) :=
    hpres.integrable_comp_of_integrable (@freeScore_integrable n (μ : Measure ℝᵒᵈ) hdual hμ' b (a-b))
  have hbound : (∫ s, W s ∂(ν : Measure State)) ≤ ∫ s, U s + V s ∂(ν : Measure State) := by
    refine integral_mono_ae hiW (hiU.add hiV) ?_
    filter_upwards [hν.localRule] with s hs
    exact freeScore_stationary_bound n s hs a b
  rw [integral_add hiU hiV,hU,zero_add] at hbound
  have hmap := integral_map_of_stronglyMeasurable (μ := (ν : Measure State))
    hpres.measurable (freeScore_measurable n b (a-b)).stronglyMeasurable
  rw [hpres.map_eq] at hmap
  exact hmap.trans_le (hbound.trans hV)

/-- Exact nonpositive expected free score for the true supporting
label, with ConditionB (including the fixed Uniform law). -/
theorem freeMean_nonpositive_stationary (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (a : ℝ) (ha : (∫ x,x ∂μ) < a) (n : ℕ) :
    freeMean n (μ : Measure ℝᵒᵈ) (price μ a) (a-price μ a) ≤ 0 := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := by exact inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨C,hC,hb⟩ := freeMean_stationary_sqrt μ hμ a ha
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ), 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1 := by
    change ∀ᵐ w ∂μ, w ∈ Icc (0:ℝ) 1
    rw [← hμ.support]
    exact Measure.support_mem_ae
  exact @freeMean_nonpositive_of_sqrt (μ : Measure ℝᵒᵈ) hdual hμ' (price μ a) (a-price μ a) C hC.le hb n

#print axioms freeMean_nonpositive_stationary
/-- Direct formal theorem matching the manuscript's (12.2) lower tail
for bounded ConditionB weights and the supporting shape label.
The finite antidiagonal scale A comes from the actual preferred minima.
No remaining free-mean, stopping, or BK hypotheses. -/
theorem conditionB_lower_tail_12_2 {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (a u r z : ℝ) (ha : (∫ x,x ∂μ) < a) (hu : 0 ≤ u) (hr : 0 < r) (hz : 0 ≤ z)
    (hgood : r ≤ (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real
      (highEndpoint y (price μ a) (a-price μ a) u)) :
    let b := price μ a
    let d := a-b
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real
      {x | endpointScore y x b d ≤ -z} ≤
      Real.exp (1/2 - z/(4*(23+|b|+|d|)*(u/r+A/r^2))) := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := by exact inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only
  let b := price μ a
  let d := a-b
  let A := timeScale n (μ : Measure ℝᵒᵈ) b d
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ), 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1 := by
    change ∀ᵐ w ∂μ, w ∈ Icc (0:ℝ) 1
    rw [← hμ.support]
    exact Measure.support_mem_ae
  have hA : 1 ≤ A := timeScale_ge_one n _ b d
  have hpre : ∀ h ≤ n, ∃ y : Fin (h+1), endpointNegMean h y (μ : Measure ℝᵒᵈ) b d ≤ A :=
    timeScale_preferred n _ b d
  have hmean := freeMean_nonpositive_stationary μ hμ a ha n
  have htail := @finite_LPP_lower_tail_exp n y (μ : Measure ℝᵒᵈ) hdual hμ' b d A u r z
    (by linarith) hu hr hz hpre hmean hgood
  dsimp only at htail
  have hcompare := tail_scale_comparison A u r (|b|+|d|) z hA hu hr (hgood.trans measureReal_le_one)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) hz
  have he : u+2*(1+2*A+8*A/r)+|b|+|d|+1 = u+2*(1+2*A+8*A/r)+(|b|+|d|)+1 := by ring
  rw [he] at htail
  have h' := htail.trans hcompare
  change (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real
    {x | endpointScore y x b d ≤ -z} ≤ Real.exp (1/2-z/(4*(23+|b|+|d|)*(u/r+A/r^2)))
  rw [show 23+(|b|+|d|)=23+|b|+|d| by ring] at h'
  exact h'

#print axioms conditionB_lower_tail_12_2
/-- Same theorem in the draft's own dual parameter d, where
b(d) = max_v (g(v)-dv) is the actual shape intercept. -/
theorem conditionB_slope_lower_tail {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d u r z : ℝ) (hu : 0 ≤ u) (hr : 0 < r) (hz : 0 ≤ z)
    (hgood : r ≤ (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real
      (highEndpoint y (LPP.Landscape.intercept (simplex μ) d) d u)) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real
      {x | endpointScore y x b d ≤ -z} ≤
      Real.exp (1/2 - z/(4*(23+|b|+|d|)*(u/r+A/r^2))) := by
  have hb := price_label hμ d
  have hd : label μ d - price μ (label μ d) = d := slope_label hμ d
  have hgood' : r ≤ (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real
      (highEndpoint y (price μ (label μ d)) (label μ d-price μ (label μ d)) u) := by
    rwa [hd,hb]
  have hh := conditionB_lower_tail_12_2 y μ hμ (label μ d) u r z (mean_lt_label hμ d) hu hr hz hgood'
  dsimp only at hh ⊢
  rwa [hd,hb] at hh

/-- The fixed non-integrable Uniform(0,1) law: no extra probability or
curvature assumptions. The endpoint event probability r is exactly
the input premise in equation (12.2). -/
theorem uniform_lower_tail_12_2 {n : ℕ} (y : Fin (n+1))
    (d u r z : ℝ) (hu : 0 ≤ u) (hr : 0 < r) (hz : 0 ≤ z)
    (hgood : r ≤ (Measure.infinitePi (fun _ : Site n => (LPP.uniformWeights : Measure ℝᵒᵈ))).real
      (highEndpoint y (LPP.Landscape.intercept (simplex LPP.uniformWeights) d) d u)) :
    let b := LPP.Landscape.intercept (simplex LPP.uniformWeights) d
    let A := timeScale n (LPP.uniformWeights : Measure ℝᵒᵈ) b d
    (Measure.infinitePi (fun _ : Site n => (LPP.uniformWeights : Measure ℝᵒᵈ))).real
      {x | endpointScore y x b d ≤ -z} ≤
      Real.exp (1/2 - z/(4*(23+|b|+|d|)*(u/r+A/r^2))) :=
  conditionB_slope_lower_tail y LPP.uniformWeights LPP.uniform_conditionB d u r z hu hr hz hgood

#print axioms conditionB_slope_lower_tail
#print axioms uniform_lower_tail_12_2
end KpzJumpAudit.FiniteLPP
