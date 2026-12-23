import JumpFreeConcat
import Mathlib.Probability.Independence.Integration

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem product_functions_independent {ι α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (a : α) (S T : Set ι) (hd : Disjoint S T)
    (F : (ι → α) → β) (G : (ι → α) → γ)
    (hmF : Measurable F) (hmG : Measurable G)
    (hF : ∀ x y, EqOn x y S → F x = F y)
    (hG : ∀ x y, EqOn x y T → G x = G y) :
    IndepFun F G (Measure.infinitePi μ) := by
  classical
  let fill (U : Set ι) (z : U → α) (i : ι) := if hi : i ∈ U then z ⟨i,hi⟩ else a
  let read (U : Set ι) (x : ι → α) (i : U) := x i.val
  have hf (U : Set ι) : Measurable (fill U) := by
    refine Measurable.of_eval fun i => ?_
    unfold fill
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hread (U : Set ι) (x : ι → α) : EqOn x (fill U (read U x)) U := by
    intro i hi
    simp [fill,read,hi]
  have eF : F = (F ∘ fill S) ∘ read S := funext fun x => hF x _ (hread S x)
  have eG : G = (G ∘ fill T) ∘ read T := funext fun x => hG x _ (hread T x)
  have hind : IndepFun (read S) (read T) (Measure.infinitePi μ) := by
    have hi : iIndepFun (fun (i : ι) (x : ι → α) => x i) (Measure.infinitePi μ) :=
      iIndepFun_infinitePi (P := μ) (X := fun _ x => x) (fun _ => measurable_id)
    exact hi.indepFun_set S T hd (fun _ => measurable_pi_apply _)
  rw [eF,eG]
  exact hind.comp (hmF.comp (hf S)) (hmG.comp (hf T))

theorem freeScore_integrable (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1) (b d : ℝ) :
    Integrable (fun x => freeScore n x b d) (Measure.infinitePi (fun _ : Site n => μ)) := by
  refine Integrable.of_bound (freeScore_measurable n b d).aestronglyMeasurable
    ((n:ℝ)*(1+|b|+|d|)) ?_
  filter_upwards [bounded_weights_ae n μ hμ] with x hx
  obtain ⟨y,hy⟩ := freeScore_attained n x b d
  rw [Real.norm_eq_abs,hy]
  exact endpoint_abs_bound y x b d hx

theorem endpoint_eq_of_read {n : ℕ} (y : Fin (n+1)) (b d : ℝ)
    (x x' : Site n → ℝᵒᵈ)
    (he : ∀ p : Path n y, prefixScore x b d p n = prefixScore x' b d p n) :
    endpointScore y x b d = endpointScore y x' b d := by
  unfold endpointScore
  congr 1
  funext p
  exact he p

theorem free_eq_of_read (n : ℕ) (b d : ℝ) (x x' : Site n → ℝᵒᵈ)
    (he : ∀ y : Fin (n+1), endpointScore y x b d = endpointScore y x' b d) :
    freeScore n x b d = freeScore n x' b d := by
  unfold freeScore
  congr 1
  funext y
  exact he y

theorem freeScore_no_initial_read (n : ℕ) (b d : ℝ) {x x' : Site n → ℝᵒᵈ}
    (h : EqOn x x' {v | 0 < layer v}) : freeScore n x b d = freeScore n x' b d := by
  apply free_eq_of_read
  intro y
  apply endpoint_eq_of_read
  intro p
  have he := suffix_depends p b d 0 (Nat.zero_le n) h
  simpa [prefix_zero] using he

def freeMean (n : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) : ℝ :=
  ∫ x, freeScore n x b d ∂Measure.infinitePi (fun _ : Site n => μ)

theorem translated_law (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (N t y h : ℕ) (ht : t+h ≤ N) (hy : y+h ≤ N) :
    MeasurePreserving (fun (x : Site N → ℝᵒᵈ) (v : Site h) => x (translateSite N t y h ht hy v))
      (Measure.infinitePi (fun _ : Site N => μ)) (Measure.infinitePi (fun _ : Site h => μ)) :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (translate_injective N t y h ht hy)⟩

/-- Expected free maximum is superadditive in time. An earliest
maximizing endpoint selects a translated fresh independent suffix. -/
theorem freeMean_superadditive (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d : ℝ) (m n : ℕ) :
    freeMean m μ b d + freeMean n μ b d ≤ freeMean (m+n) μ b d := by
  classical
  let N := m+n
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let fp (x : Site N → ℝᵒᵈ) (v : Site m) := x (translateSite N 0 0 m (by omega) (by omega) v)
  let fq (y : Fin (m+1)) (x : Site N → ℝᵒᵈ) (v : Site n) :=
    x (translateSite N m y.val n (by omega) (by omega) v)
  let F (x : Site N → ℝᵒᵈ) := freeScore m (fp x) b d
  let Y (y : Fin (m+1)) (x : Site N → ℝᵒᵈ) := freeScore n (fq y x) b d
  let E (y : Fin (m+1)) : Set (Site N → ℝᵒᵈ) := {x | endpointScore y (fp x) b d = F x}
  let S := {v : Site N | layer v ≤ m}
  let T := {v : Site N | m < layer v}
  let C := firstEvent E
  have hp : MeasurePreserving fp M (Measure.infinitePi (fun _ : Site m => μ)) :=
    translated_law μ N 0 0 m (by omega) (by omega)
  have hq (y : Fin (m+1)) : MeasurePreserving (fq y) M (Measure.infinitePi (fun _ : Site n => μ)) :=
    translated_law μ N m y.val n (by omega) (by omega)
  have hmF : Measurable F := (freeScore_measurable m b d).comp hp.measurable
  have hmY y : Measurable (Y y) := (freeScore_measurable n b d).comp (hq y).measurable
  have hiF : Integrable F M := hp.integrable_comp_of_integrable (freeScore_integrable m μ hμ b d)
  have hiY y : Integrable (Y y) M := (hq y).integrable_comp_of_integrable (freeScore_integrable n μ hμ b d)
  have hmE y : MeasurableSet (E y) :=
    measurableSet_eq_fun ((endpoint_score_measurable y b d).comp hp.measurable) hmF
  have hmC y : MeasurableSet (C y) := first_measurable E hmE y
  have hun : (⋃ y, C y) = univ := by
    rw [first_union E]
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨y,hy⟩ := freeScore_attained m (fp x) b d
    exact ⟨y,hy.symm⟩
  have hreadC (y : Fin (m+1)) (x x' : Site N → ℝᵒᵈ) (h : EqOn x x' S) :
      x ∈ C y ↔ x' ∈ C y := by
    have he : fp x = fp x' := by
      funext v
      have hS : translateSite N 0 0 m (by omega) (by omega) v ∈ S := by
        change 0+v.1.val ≤ m
        omega
      exact h hS
    have hE (j : Fin (m+1)) : x ∈ E j ↔ x' ∈ E j := by change (_ = freeScore m (fp x) b d) ↔ (_ = freeScore m (fp x') b d); simp only [he]
    change (x ∈ E y ∧ ∀ j < y, x ∉ E j) ↔ (x' ∈ E y ∧ ∀ j < y, x' ∉ E j)
    exact and_congr (hE y) (forall_congr' fun j => imp_congr_right fun _ => not_congr (hE j))
  have hreadY (y : Fin (m+1)) (x x' : Site N → ℝᵒᵈ) (h : EqOn x x' T) :
      Y y x = Y y x' := by
    apply freeScore_no_initial_read
    intro v hv
    change 0 < v.1.val at hv
    have hT : translateSite N m y.val n (by omega) (by omega) v ∈ T := by
      change m < m+v.1.val
      omega
    exact h hT
  have hd : Disjoint S T := by
    rw [Set.disjoint_left]
    intro v hv ht
    exact (not_lt_of_ge (show layer v ≤ m from hv)) (show m < layer v from ht)
  have hprod (y : Fin (m+1)) :
      ∫ x, (C y).indicator (Y y) x ∂M = M.real (C y) * freeMean n μ b d := by
    let I := (C y).indicator (fun _ : Site N → ℝᵒᵈ => (1:ℝ))
    have hmI : Measurable I := measurable_const.indicator (hmC y)
    have hind := product_functions_independent (fun _ : Site N => μ) (OrderDual.toDual (0:ℝ))
      S T hd I (Y y) hmI (hmY y)
      (fun x x' h => by unfold I; by_cases hx : x ∈ C y <;>
        simp [hx,show (x' ∈ C y) ↔ x ∈ C y from (hreadC y x x' h).symm])
      (hreadY y)
    have he : (fun x => (C y).indicator (Y y) x) = fun x => I x * Y y x := by
      funext x; by_cases hx : x ∈ C y <;> simp [I,hx]
    rw [he]
    have h := hind.integral_mul_eq_mul_integral hmI.aestronglyMeasurable (hmY y).aestronglyMeasurable
    change (∫ x, I x * Y y x ∂M) = (∫ x, I x ∂M) * ∫ x, Y y x ∂M at h
    rw [h]
    have hy : (∫ x, Y y x ∂M) = freeMean n μ b d := by
      have hmap := integral_map_of_stronglyMeasurable (μ := M) (hq y).measurable (freeScore_measurable n b d).stronglyMeasurable
      rw [(hq y).map_eq] at hmap
      exact hmap.symm
    rw [hy]
    simp [I,integral_indicator_const _ (hmC y)]
  have hsum : (∑ y, M.real (C y)) = 1 := by
    rw [← measureReal_iUnion_fintype (first_disjoint E) hmC,hun,probReal_univ]
  have hI : Integrable (fun x => ∑ y, (C y).indicator (Y y) x) M := by
    exact integrable_finsetSum _ (fun y _ => (hiY y).indicator (hmC y))
  have hsumInt : (∫ x, ∑ y, (C y).indicator (Y y) x ∂M) = freeMean n μ b d := by
    rw [integral_finsetSum _ (fun y _ => (hiY y).indicator (hmC y))]
    simp only [hprod,← Finset.sum_mul,hsum,one_mul]
  have hpoint (x : Site N → ℝᵒᵈ) : F x + (∑ y, (C y).indicator (Y y) x) ≤ freeScore N x b d := by
    have hx : x ∈ ⋃ y, C y := by rw [hun]; trivial
    obtain ⟨y,hy⟩ := mem_iUnion.mp hx
    have hsingle : (∑ j, (C j).indicator (Y j) x) = Y y x := by
      rw [Finset.sum_eq_single y,indicator_of_mem hy]
      · intro j _ hj
        exact indicator_of_notMem (fun hj' => Set.disjoint_left.mp (first_disjoint E hj) hj' hy) _
      · simp
    rw [hsingle]
    have he : endpointScore y (fp x) b d = F x := hy.1
    rw [← he]
    exact concat_free_ge m n y x b d
  have hiFull := freeScore_integrable N μ hμ b d
  have hInt : (∫ x, F x + ∑ y, (C y).indicator (Y y) x ∂M) ≤ ∫ x, freeScore N x b d ∂M :=
    integral_mono (hiF.add hI) hiFull hpoint
  rw [integral_add hiF hI,hsumInt] at hInt
  have hFmean : (∫ x, F x ∂M) = freeMean m μ b d := by
    have hmap := integral_map_of_stronglyMeasurable (μ := M) hp.measurable (freeScore_measurable m b d).stronglyMeasurable
    rw [hp.map_eq] at hmap
    exact hmap.symm
  rw [hFmean] at hInt
  exact hInt

#print axioms freeMean_superadditive
theorem superadditive_nonpos_sqrt (F : ℕ → ℝ) (h0 : 0 ≤ F 0)
    (hadd : ∀ m n, F m + F n ≤ F (m+n)) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, F n ≤ C*Real.sqrt n) (n : ℕ) : F n ≤ 0 := by
  have hmul (k : ℕ) : (k:ℝ)*F n ≤ F (k*n) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [Nat.succ_mul,Nat.cast_succ]
      linarith only [ih,hadd (k*n) n,show ((k:ℝ)+1)*F n = (k:ℝ)*F n+F n by ring]
  by_contra! hn
  obtain ⟨q,hq⟩ := exists_nat_gt (C*Real.sqrt n/F n)
  have hqpos : 0 < (q:ℝ) := (div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hn.le).trans_lt hq
  have hlarge : C*Real.sqrt n < (q:ℝ)*F n := (div_lt_iff₀ hn).mp hq
  have hh := (hmul (q*q)).trans (hbound (q*q*n))
  push_cast at hh
  rw [Real.sqrt_mul (by positivity : 0 ≤ (q:ℝ)*(q:ℝ)), ← sq, Real.sqrt_sq hqpos.le] at hh
  have hcontr : C*(q:ℝ)*Real.sqrt n < (q:ℝ)*(q:ℝ)*F n := by
    nlinarith only [mul_lt_mul_of_pos_left hlarge hqpos]
  nlinarith only [hh,hcontr]

theorem freeMean_zero (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] (b d : ℝ) :
    freeMean 0 μ b d = 0 := by
  have he : (fun x => freeScore 0 x b d) = fun _ => 0 := by
    funext x
    obtain ⟨y,hy⟩ := freeScore_attained 0 x b d
    obtain ⟨p,hp⟩ := endpointScore_attained y x b d
    rw [hy,hp,prefix_zero]
  simp [freeMean,he]

theorem freeMean_nonpositive_of_sqrt (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, freeMean n μ b d ≤ C*Real.sqrt n)
    (n : ℕ) : freeMean n μ b d ≤ 0 :=
  superadditive_nonpos_sqrt (fun n => freeMean n μ b d) (by rw [freeMean_zero μ b d])
    (freeMean_superadditive μ hμ b d) C hC hbound n

#print axioms freeMean_nonpositive_of_sqrt
end KpzJumpAudit.FiniteLPP
