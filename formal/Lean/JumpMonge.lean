import JumpScaleAdd
import JumpStationaryMean

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem endpoint_vertex_x {n : ℕ} {y : Fin (n+1)} (p : Path n y) :
    (vertex p n).2 = y := vertex_after_end p n le_rfl

/-- Oppositely ordered endpoints force a meeting; the difference of the
two horizontal positions changes by at most one per layer. -/
theorem crossing_shifted {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (hcross : z.val+1 ≤ y.val) :
    ∃ t ≤ n, (vertex p t).2.val = (vertex q t).2.val+1 := by
  have hn : ∃ t, (vertex q t).2.val+1 ≤ (vertex p t).2.val := by
    exact ⟨n,by rw [endpoint_vertex_x p,endpoint_vertex_x q]; exact hcross⟩
  let t := Nat.find hn
  have ht : t ≤ n := Nat.find_min' hn (by rw [endpoint_vertex_x p,endpoint_vertex_x q]; exact hcross)
  have hspec := Nat.find_spec hn
  have htpos : 0 < t := by
    by_contra! h
    have he : t=0 := Nat.eq_zero_of_le_zero h
    change (vertex q t).2.val+1 ≤ (vertex p t).2.val at hspec
    rw [he,vertex_start_x p,vertex_start_x q] at hspec
    omega
  have hprev : t-1 < t := by omega
  have hmin := Nat.find_min hn hprev
  change (vertex q t).2.val+1 ≤ (vertex p t).2.val at hspec
  change ¬ (vertex q (t-1)).2.val+1 ≤ (vertex p (t-1)).2.val at hmin
  have hp := vertex_step p (t-1) (by omega : t-1 < n)
  have hq := vertex_step q (t-1) (by omega : t-1 < n)
  have he : t-1+1=t := by omega
  rw [he] at hp hq
  exact ⟨t,ht,by omega⟩

/-- The two exchanged tails, shifted by one spatial site. Coordinates
stay admissible and their displacements are the exchanged endpoints. -/
def swapLeft {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (t : ℕ) (ht : t ≤ n) (he : (vertex p t).2.val = (vertex q t).2.val+1)
    (hz : z.val+1 ≤ n) : Path n ⟨z.val+1,Nat.lt_succ_of_le hz⟩ := by
  let f (i : Fin (n+1)) : Fin (n+1) :=
    if i.val ≤ t then p.val i else ⟨(q.val i).val+1, by
      have h := path_le_endpoint q i
      omega⟩
  have hfL (i : Fin (n+1)) (hi : i.val ≤ t) : f i=p.val i := by simp [f,hi]
  have hfR (i : Fin (n+1)) (hi : t ≤ i.val) : (f i).val=(q.val i).val+1 := by
    rcases lt_or_eq_of_le hi with hlt | heq
    · simp [f,not_le_of_gt hlt]
    · have htime : time n t=i := Fin.ext (by rw [time_val ht,heq])
      rw [hfL i (by omega)]
      simpa [vertex,htime] using he
  refine ⟨f,?_,?_,?_⟩
  · rw [hfL _ (Nat.zero_le t)]
    exact p.property.1
  · apply Fin.ext
    rw [hfR _ ht,q.property.2.1]
  · intro i
    by_cases hi : i.val+1 ≤ t
    · rw [hfL _ (by change i.val ≤ t;omega),hfL _ hi]
      exact p.property.2.2 i
    · have ht' : t ≤ i.val := by omega
      rw [hfR _ ht',hfR _ (by change t ≤ i.val+1;omega)]
      obtain ⟨h1,h2⟩ := q.property.2.2 i
      omega

def swapRight {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (t : ℕ) (ht : t ≤ n) (he : (vertex p t).2.val = (vertex q t).2.val+1) :
    Path n ⟨y.val-1,lt_of_le_of_lt (Nat.sub_le ..) y.isLt⟩ := by
  let f (i : Fin (n+1)) : Fin (n+1) :=
    if i.val ≤ t then q.val i else ⟨(p.val i).val-1,lt_of_le_of_lt (Nat.sub_le ..) (p.val i).isLt⟩
  have hm : Monotone p.val := Fin.monotone_iff_le_succ.mpr fun i => (p.property.2.2 i).1
  have hfL (i : Fin (n+1)) (hi : i.val ≤ t) : f i=q.val i := by simp [f,hi]
  have hfR (i : Fin (n+1)) (hi : t ≤ i.val) : (f i).val=(p.val i).val-1 := by
    rcases lt_or_eq_of_le hi with hlt | heq
    · simp [f,not_le_of_gt hlt]
    · have htime : time n t=i := Fin.ext (by rw [time_val ht,heq])
      rw [hfL i (by omega)]
      have hh : (p.val i).val=(q.val i).val+1 := by simpa [vertex,htime] using he
      omega
  refine ⟨f,?_,?_,?_⟩
  · rw [hfL _ (Nat.zero_le t)]
    exact q.property.1
  · apply Fin.ext
    rw [hfR _ ht,p.property.2.1]
  · intro i
    by_cases hi : i.val+1 ≤ t
    · rw [hfL _ (by change i.val ≤ t;omega),hfL _ hi]
      exact q.property.2.2 i
    · have ht' : t ≤ i.val := by omega
      rw [hfR _ ht',hfR _ (by change t ≤ i.val+1;omega)]
      obtain ⟨h1,h2⟩ := p.property.2.2 i
      omega

theorem swapLeft_vertex_left {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (t : ℕ) (ht : t ≤ n) (he : (vertex p t).2.val = (vertex q t).2.val+1)
    (hz : z.val+1 ≤ n) (i : ℕ) (hi : i ≤ t) :
    vertex (swapLeft p q t ht he hz) i = vertex p i := by
  have hh : (time n i).val ≤ t := (min_le_left ..).trans hi
  simp [swapLeft,vertex,hh]

theorem swapRight_vertex_left {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (t : ℕ) (ht : t ≤ n) (he : (vertex p t).2.val = (vertex q t).2.val+1)
    (i : ℕ) (hi : i ≤ t) :
    vertex (swapRight p q t ht he) i = vertex q i := by
  have hh : (time n i).val ≤ t := (min_le_left ..).trans hi
  simp [swapRight,vertex,hh]

theorem swapLeft_vertex_right {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (t : ℕ) (ht : t ≤ n) (he : (vertex p t).2.val = (vertex q t).2.val+1)
    (hz : z.val+1 ≤ n) (i : ℕ) (hi : t < i) (hin : i ≤ n) :
    (vertex (swapLeft p q t ht he hz) i).2.val = (vertex q i).2.val+1 := by
  have hh : ¬ (time n i).val ≤ t := by rw [time_val hin]; omega
  simp [swapLeft,vertex,hh]

theorem swapRight_vertex_right {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (t : ℕ) (ht : t ≤ n) (he : (vertex p t).2.val = (vertex q t).2.val+1)
    (i : ℕ) (hi : t < i) (hin : i ≤ n) :
    (vertex (swapRight p q t ht he) i).2.val +1 = (vertex p i).2.val := by
  have hh : ¬ (time n i).val ≤ t := by rw [time_val hin]; omega
  have hm : Monotone p.val := Fin.monotone_iff_le_succ.mpr fun i => (p.property.2.2 i).1
  have hti : time n t ≤ time n i := by change _ ≤ _;simp [time,min_eq_left ht,min_eq_left hin];omega
  have hmono : (vertex p t).2.val ≤ (vertex p i).2.val := hm hti
  have hpos : 1 ≤ (vertex p i).2.val := by omega
  simp [swapRight,vertex,hh]
  change 1 ≤ (p.val (time n i)).val at hpos
  omega

/-- Translation into the common n+1 square: starts 0 and 1. -/
def shiftEnv (n a : ℕ) (ha : a ≤ 1) (x : Site (n+1) → ℝᵒᵈ) (v : Site n) : ℝᵒᵈ :=
  x (translateSite (n+1) 0 a n (by omega) (by omega) v)

/-- Common-environment arrival weight sums are conserved by swapping
tails. The centering planes are conserved as well. -/
theorem swap_score_sum {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (t : ℕ) (ht : t ≤ n) (he : (vertex p t).2.val = (vertex q t).2.val+1)
    (hz : z.val+1 ≤ n) (hy : 1 ≤ y.val) (x : Site (n+1) → ℝᵒᵈ) (b d : ℝ) :
    prefixScore (shiftEnv n 0 (by omega) x) b d p n +
      prefixScore (shiftEnv n 1 (by omega) x) b d q n =
    prefixScore (shiftEnv n 0 (by omega) x) b d (swapLeft p q t ht he hz) n +
      prefixScore (shiftEnv n 1 (by omega) x) b d (swapRight p q t ht he) n := by
  rw [prefix_plane _ b d p n le_rfl,prefix_plane _ b d q n le_rfl,
    prefix_plane _ b d _ n le_rfl,prefix_plane _ b d _ n le_rfl,
    endpoint_vertex_x p,endpoint_vertex_x q,
    endpoint_vertex_x (swapLeft p q t ht he hz),endpoint_vertex_x (swapRight p q t ht he)]
  have hsum :
      (∑ j ∈ Finset.range n, OrderDual.ofDual (shiftEnv n 0 (by omega) x (vertex p (j+1)))) +
      (∑ j ∈ Finset.range n, OrderDual.ofDual (shiftEnv n 1 (by omega) x (vertex q (j+1)))) =
      (∑ j ∈ Finset.range n, OrderDual.ofDual (shiftEnv n 0 (by omega) x (vertex (swapLeft p q t ht he hz) (j+1)))) +
      (∑ j ∈ Finset.range n, OrderDual.ofDual (shiftEnv n 1 (by omega) x (vertex (swapRight p q t ht he) (j+1)))) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    by_cases hjt : j+1 ≤ t
    · rw [swapLeft_vertex_left p q t ht he hz (j+1) hjt,
        swapRight_vertex_left p q t ht he (j+1) hjt]
    · have hjt' : t < j+1 := by omega
      have eL : translateSite (n+1) 0 0 n (by omega) (by omega)
          (vertex (swapLeft p q t ht he hz) (j+1)) =
        translateSite (n+1) 0 1 n (by omega) (by omega) (vertex q (j+1)) := by
        apply Prod.ext <;> apply Fin.ext
        · rfl
        · simp [translateSite,swapLeft_vertex_right p q t ht he hz (j+1) hjt' hjn,add_comm]
      have eR : translateSite (n+1) 0 1 n (by omega) (by omega)
          (vertex (swapRight p q t ht he) (j+1)) =
        translateSite (n+1) 0 0 n (by omega) (by omega) (vertex p (j+1)) := by
        apply Prod.ext <;> apply Fin.ext
        · rfl
        · have hswap := swapRight_vertex_right p q t ht he (j+1) hjt' hjn
          simp only [translateSite]
          omega
      unfold shiftEnv
      rw [eL,eR,add_comm]
  simp only [Fin.val_mk,Nat.cast_add,Nat.cast_one,Nat.cast_sub hy]
  linarith only [hsum]

#print axioms crossing_shifted
#print axioms swap_score_sum
/-- Pointwise Monge inequality in one common iid square. -/
theorem endpoint_monge {n : ℕ} (j : ℕ) (hj : 0 < j) (hjn : j < n)
    (x : Site (n+1) → ℝᵒᵈ) (b d : ℝ) :
    endpointScore (⟨j+1,by omega⟩ : Fin (n+1)) (shiftEnv n 0 (by omega) x) b d +
      endpointScore (⟨j-1,by omega⟩ : Fin (n+1)) (shiftEnv n 1 (by omega) x) b d ≤
    endpointScore (⟨j,by omega⟩ : Fin (n+1)) (shiftEnv n 0 (by omega) x) b d +
      endpointScore (⟨j,by omega⟩ : Fin (n+1)) (shiftEnv n 1 (by omega) x) b d := by
  let y : Fin (n+1) := ⟨j+1,by omega⟩
  let z : Fin (n+1) := ⟨j-1,by omega⟩
  let k : Fin (n+1) := ⟨j,by omega⟩
  let x₀ := shiftEnv n 0 (by omega) x
  let x₁ := shiftEnv n 1 (by omega) x
  obtain ⟨p,hp⟩ := endpointScore_attained y x₀ b d
  obtain ⟨q,hq⟩ := endpointScore_attained z x₁ b d
  have hcross : z.val+1 ≤ y.val := by dsimp [y,z];omega
  obtain ⟨t,ht,he⟩ := crossing_shifted p q hcross
  have hz : z.val+1 ≤ n := by dsimp [z];omega
  have hy : 1 ≤ y.val := by dsimp [y];omega
  let p' := swapLeft p q t ht he hz
  let q' := swapRight p q t ht he
  have hsum := swap_score_sum p q t ht he hz hy x b d
  have hl : prefixScore x₀ b d p' n ≤ endpointScore (⟨z.val+1,Nat.lt_succ_of_le hz⟩ : Fin (n+1)) x₀ b d :=
    Finset.le_sup' (s := Finset.univ) (fun p => prefixScore x₀ b d p n) (Finset.mem_univ p')
  have hr : prefixScore x₁ b d q' n ≤ endpointScore (⟨y.val-1,lt_of_le_of_lt (Nat.sub_le ..) y.isLt⟩ : Fin (n+1)) x₁ b d :=
    Finset.le_sup' (s := Finset.univ) (fun p => prefixScore x₁ b d p n) (Finset.mem_univ q')
  have hekL : (⟨z.val+1,Nat.lt_succ_of_le hz⟩ : Fin (n+1))=k := Fin.ext (by dsimp [z,k] <;> omega)
  have hekR : (⟨y.val-1,lt_of_le_of_lt (Nat.sub_le ..) y.isLt⟩ : Fin (n+1))=k := Fin.ext (by dsimp [y,k] <;> omega)
  have eL := congrArg (fun v : Fin (n+1) => endpointScore v x₀ b d) hekL
  have eR := congrArg (fun v : Fin (n+1) => endpointScore v x₁ b d) hekR
  change endpointScore y x₀ b d+endpointScore z x₁ b d ≤ endpointScore k x₀ b d+endpointScore k x₁ b d
  change prefixScore x₀ b d p n+prefixScore x₁ b d q n =
    prefixScore x₀ b d p' n+prefixScore x₁ b d q' n at hsum
  linarith only [hp,hq,hsum,hl,hr,eL,eR]

def endpointMean (n : ℕ) (y : Fin (n+1)) (μ : Measure ℝᵒᵈ) (b d : ℝ) : ℝ :=
  ∫ x, endpointScore y x b d ∂Measure.infinitePi (fun _ : Site n => μ)

theorem endpoint_integrable {n : ℕ} (y : Fin (n+1)) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d : ℝ) : Integrable (fun x => endpointScore y x b d)
      (Measure.infinitePi (fun _ : Site n => μ)) := by
  refine Integrable.of_bound (endpoint_score_measurable y b d).aestronglyMeasurable
    ((n:ℝ)*(1+|b|+|d|)) ?_
  filter_upwards [bounded_weights_ae n μ hμ] with x hx
  rw [Real.norm_eq_abs]
  exact endpoint_abs_bound y x b d hx

/-- Discrete concavity of the mean endpoint score. The two shifted
evaluations are made on the SAME weight environment. -/
theorem endpointMean_concave (n j : ℕ) (hj : 0 < j) (hjn : j < n)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1) (b d : ℝ) :
    endpointMean n ⟨j-1,by omega⟩ μ b d + endpointMean n ⟨j+1,by omega⟩ μ b d ≤
      2*endpointMean n ⟨j,by omega⟩ μ b d := by
  let M := Measure.infinitePi (fun _ : Site (n+1) => μ)
  let x₀ := shiftEnv n 0 (by omega)
  let x₁ := shiftEnv n 1 (by omega)
  let y : Fin (n+1) := ⟨j+1,by omega⟩
  let z : Fin (n+1) := ⟨j-1,by omega⟩
  let k : Fin (n+1) := ⟨j,by omega⟩
  have h₀ : MeasurePreserving x₀ M (Measure.infinitePi (fun _ : Site n => μ)) :=
    translated_law μ (n+1) 0 0 n (by omega) (by omega)
  have h₁ : MeasurePreserving x₁ M (Measure.infinitePi (fun _ : Site n => μ)) :=
    translated_law μ (n+1) 0 1 n (by omega) (by omega)
  have hi (v : Fin (n+1)) := endpoint_integrable v μ hμ b d
  have hp : (∫ x, endpointScore y (x₀ x) b d + endpointScore z (x₁ x) b d ∂M) ≤
    ∫ x, endpointScore k (x₀ x) b d + endpointScore k (x₁ x) b d ∂M :=
    integral_mono ((h₀.integrable_comp_of_integrable (hi y)).add (h₁.integrable_comp_of_integrable (hi z)))
      ((h₀.integrable_comp_of_integrable (hi k)).add (h₁.integrable_comp_of_integrable (hi k)))
      (fun x => endpoint_monge j hj hjn x b d)
  have hi0 (v : Fin (n+1)) : Integrable (fun x => endpointScore v (x₀ x) b d) M := h₀.integrable_comp_of_integrable (hi v)
  have hi1 (v : Fin (n+1)) : Integrable (fun x => endpointScore v (x₁ x) b d) M := h₁.integrable_comp_of_integrable (hi v)
  rw [integral_add (hi0 y) (hi1 z),integral_add (hi0 k) (hi1 k)] at hp
  have hmean (f : (Site (n+1) → ℝᵒᵈ) → Site n → ℝᵒᵈ)
      (hf : MeasurePreserving f M (Measure.infinitePi (fun _ : Site n => μ))) (v : Fin (n+1)) :
      (∫ x, endpointScore v (f x) b d ∂M) = endpointMean n v μ b d := by
    have h := integral_map_of_stronglyMeasurable (μ := M) hf.measurable (endpoint_score_measurable v b d).stronglyMeasurable
    rw [hf.map_eq] at h
    exact h.symm
  rw [hmean x₀ h₀ y,hmean x₁ h₁ z,hmean x₀ h₀ k,hmean x₁ h₁ k] at hp
  change endpointMean n z μ b d+endpointMean n y μ b d ≤ 2*endpointMean n k μ b d
  linarith only [hp]

#print axioms endpoint_monge
#print axioms endpointMean_concave
theorem endpoint_monge_general {n : ℕ} (y z : Fin (n+1))
    (hcross : z.val+1 ≤ y.val) (x : Site (n+1) → ℝᵒᵈ) (b d : ℝ) :
    endpointScore y (shiftEnv n 0 (by omega) x) b d +
      endpointScore z (shiftEnv n 1 (by omega) x) b d ≤
    endpointScore (⟨z.val+1,by omega⟩ : Fin (n+1)) (shiftEnv n 0 (by omega) x) b d +
      endpointScore (⟨y.val-1,by omega⟩ : Fin (n+1)) (shiftEnv n 1 (by omega) x) b d := by
  let x₀ := shiftEnv n 0 (by omega) x
  let x₁ := shiftEnv n 1 (by omega) x
  obtain ⟨p,hp⟩ := endpointScore_attained y x₀ b d
  obtain ⟨q,hq⟩ := endpointScore_attained z x₁ b d
  obtain ⟨t,ht,he⟩ := crossing_shifted p q hcross
  have hz : z.val+1 ≤ n := by omega
  have hy : 1 ≤ y.val := by omega
  let p' := swapLeft p q t ht he hz
  let q' := swapRight p q t ht he
  have hsum := swap_score_sum p q t ht he hz hy x b d
  have hl : prefixScore x₀ b d p' n ≤ endpointScore (⟨z.val+1,Nat.lt_succ_of_le hz⟩ : Fin (n+1)) x₀ b d :=
    Finset.le_sup' (s := Finset.univ) (fun p => prefixScore x₀ b d p n) (Finset.mem_univ p')
  have hr : prefixScore x₁ b d q' n ≤ endpointScore (⟨y.val-1,lt_of_le_of_lt (Nat.sub_le ..) y.isLt⟩ : Fin (n+1)) x₁ b d :=
    Finset.le_sup' (s := Finset.univ) (fun p => prefixScore x₁ b d p n) (Finset.mem_univ q')
  change endpointScore y x₀ b d+endpointScore z x₁ b d ≤
    endpointScore (⟨z.val+1,Nat.lt_succ_of_le hz⟩ : Fin (n+1)) x₀ b d+
      endpointScore (⟨y.val-1,lt_of_le_of_lt (Nat.sub_le ..) y.isLt⟩ : Fin (n+1)) x₁ b d
  change prefixScore x₀ b d p n+prefixScore x₁ b d q n =
    prefixScore x₀ b d p' n+prefixScore x₁ b d q' n at hsum
  linarith only [hp,hq,hsum,hl,hr]

#print axioms endpoint_monge_general
end KpzJumpAudit.FiniteLPP
