import JumpContinuation

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Reflect [0,y] about y/2, leave all other coordinate positions fixed.
This is a genuine permutation of the full square, not a partial map. -/
def flipX {n : ℕ} (y x : Fin (n+1)) : Fin (n+1) :=
  if x.val ≤ y.val then ⟨y.val-x.val,by omega⟩ else x

theorem flipX_val {n : ℕ} {y x : Fin (n+1)} (h : x.val ≤ y.val) :
    (flipX y x).val = y.val-x.val := by simp [flipX,h]

theorem flipX_involutive {n : ℕ} (y : Fin (n+1)) : Function.Involutive (flipX y) := by
  intro x
  by_cases hx : x.val ≤ y.val
  · have h' : (flipX y x).val ≤ y.val := by rw [flipX_val hx]; omega
    apply Fin.ext
    rw [flipX_val h',flipX_val hx]
    omega
  · simp [flipX,hx]

def reflectSite {n : ℕ} (y : Fin (n+1)) (v : Site n) : Site n :=
  (v.1.rev,flipX y v.2)

theorem reflect_involutive {n : ℕ} (y : Fin (n+1)) :
    Function.Involutive (reflectSite y) := by
  intro v
  exact Prod.ext (Fin.rev_involutive v.1) (flipX_involutive y v.2)

theorem path_le_endpoint {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : Fin (n+1)) :
    (p.val i).val ≤ y.val := by
  have hm : Monotone p.val := Fin.monotone_iff_le_succ.mpr fun j => (p.property.2.2 j).1
  have hi : i ≤ Fin.last n := Nat.le_of_lt_succ i.isLt
  have h := hm hi
  rw [p.property.2.1] at h
  exact h

def reversePath {n : ℕ} {y : Fin (n+1)} (p : Path n y) : Path n y := by
  let f := fun i : Fin (n+1) => flipX y (p.val i.rev)
  refine ⟨f,?_,?_,?_⟩
  · apply Fin.ext
    simp [f,Fin.rev_zero,p.property.2.1,flipX]
  · apply Fin.ext
    simp [f,Fin.rev_last,p.property.1,flipX]
  · intro i
    have h := p.property.2.2 i.rev
    change (flipX y (p.val (Fin.castSucc i).rev)).val ≤
      (flipX y (p.val i.succ.rev)).val ∧
      (flipX y (p.val i.succ.rev)).val ≤ (flipX y (p.val (Fin.castSucc i).rev)).val + 1
    rw [Fin.rev_castSucc,Fin.rev_succ,flipX_val (path_le_endpoint p i.rev.succ),
      flipX_val (path_le_endpoint p (Fin.castSucc i.rev))]
    omega

theorem reverse_vertex {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) (hi : i ≤ n) :
    vertex (reversePath p) i = reflectSite y (vertex p (n-i)) := by
  have ht : (time n i).rev = time n (n-i) := by
    apply Fin.ext
    rw [Fin.val_rev,time_val hi,time_val (Nat.sub_le _ _)]
    omega
  exact Prod.ext (by simp [vertex,reflectSite,← ht]) (by simp [vertex,reflectSite,reversePath,ht])

theorem reverse_prefix_weights {n : ℕ} {y : Fin (n+1)} (p : Path n y)
    (x : Site n → ℝᵒᵈ) (i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ Finset.range (n-i), OrderDual.ofDual ((fun v => x (reflectSite y v))
      (vertex (reversePath p) (j+1)))) =
       ∑ j ∈ Finset.Ico i n, OrderDual.ofDual (x (vertex p j)) := by
  rw [Finset.sum_Ico_eq_sum_range,← Finset.sum_range_reflect
    (fun j => OrderDual.ofDual (x (vertex p (i+j)))) (n-i)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [reverse_vertex p (j+1) (by omega)]
  change OrderDual.ofDual (x (reflectSite y (reflectSite y (vertex p (n-(j+1)))))) = _
  rw [reflect_involutive y (vertex p (n-(j+1)))]
  have h : n-(j+1)=i+(n-i-1-j) := by omega
  rw [h]

theorem shift_interval_sum (f : ℕ → ℝ) (i n : ℕ) (hi : i ≤ n) :
    (∑ j ∈ Finset.Ico i n, f (j+1)) =
      (∑ j ∈ Finset.Ico i n, f j) + f n - f i := by
  have h₁ : (∑ j ∈ Finset.range n, f (j+1)) + f 0 =
      (∑ j ∈ Finset.range n, f j) + f n := by
    rw [← Finset.sum_range_succ',Finset.sum_range_succ]
  have h₂ : (∑ j ∈ Finset.range i, f (j+1)) + f 0 =
      (∑ j ∈ Finset.range i, f j) + f i := by
    rw [← Finset.sum_range_succ',Finset.sum_range_succ]
  rw [Finset.sum_Ico_eq_sub _ hi,Finset.sum_Ico_eq_sub _ hi]
  linarith only [h₁,h₂]

/-- Reversing arrivals into departures changes a segment by precisely
its two endpoint weights. The drift plane is unchanged. -/
theorem suffix_reverse_score {n : ℕ} {y : Fin (n+1)} (p : Path n y)
    (x : Site n → ℝᵒᵈ) (b d : ℝ) (i : ℕ) (hi : i ≤ n) :
    prefixScore x b d p n-prefixScore x b d p i =
      prefixScore (fun v => x (reflectSite y v)) b d (reversePath p) (n-i) +
      OrderDual.ofDual (x (vertex p n))-OrderDual.ofDual (x (vertex p i)) := by
  have hlast : (vertex p n).2 = y := by
    have ht : time n n = Fin.last n := Fin.ext (by simp [time])
    simp [vertex,ht,p.property.2.1]
  have hr : (vertex (reversePath p) (n-i)).2.val = y.val-(vertex p i).2.val := by
    rw [reverse_vertex p (n-i) (Nat.sub_le _ _),show n-(n-i)=i by omega]
    exact flipX_val (path_le_endpoint p (time n i))
  rw [prefix_plane x b d p n le_rfl,prefix_plane x b d p i hi,
    prefix_plane _ b d _ _ (Nat.sub_le _ _),reverse_prefix_weights p x i hi,hlast,hr]
  have hsum := shift_interval_sum (fun j => OrderDual.ofDual (x (vertex p j))) i n hi
  rw [Finset.sum_Ico_eq_sub _ hi] at hsum
  have hh : ((n-i:ℕ):ℝ) = (n:ℝ)-i := Nat.cast_sub hi
  have hpos : (vertex p i).2.val ≤ y.val := path_le_endpoint p (time n i)
  rw [hh,Nat.cast_sub hpos]
  linarith only [hsum]

theorem highPrefix_measurable {n : ℕ} (y : Fin (n+1)) (b d H : ℝ) :
    MeasurableSet (highPrefix y b d H) := by
  have he : highPrefix y b d H = ⋃ p : Path n y, ⋃ i : Fin (n+1),
      {x | H < prefixScore x b d p i.val} := by
    ext x
    constructor
    · rintro ⟨p,i,hi,hp⟩
      exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_of_le hi⟩,hp⟩⟩
    · intro hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact ⟨p,i.val,Nat.le_of_lt_succ i.isLt,hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (measurable_prefixScore p b d i.val)

/-- Distributional suffix-to-prefix comparison, with the exact unit
loss for bounded weights. Reflection is measure-preserving on the
whole square, so the same forward first-hit proof applies. -/
theorem high_suffix_le_prefix {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d H : ℝ) :
    (Measure.infinitePi (fun _ : Site n => μ)).real (highSuffix y b d H) ≤
      (Measure.infinitePi (fun _ : Site n => μ)).real (highPrefix y b d (H-1)) := by
  let M := Measure.infinitePi (fun _ : Site n => μ)
  let f (x : Site n → ℝᵒᵈ) (v : Site n) := x (reflectSite y v)
  let G : Set (Site n → ℝᵒᵈ) := {x | ∀ v, 0 ≤ OrderDual.ofDual (x v) ∧ OrderDual.ofDual (x v) ≤ 1}
  have hG : ∀ᵐ x ∂M, x ∈ G := by
    exact ae_all_iff.mpr fun v => (measurePreserving_eval_infinitePi (fun _ : Site n => μ) v).quasiMeasurePreserving.ae hμ
  have hf : MeasurePreserving f M M :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (reflect_involutive y).injective⟩
  have he : M.real (highSuffix y b d H) = M.real (highSuffix y b d H ∩ G) := by
    unfold Measure.real
    congr 1
    apply measure_congr
    filter_upwards [hG] with x hx
    simp [hx]
  have hsub : highSuffix y b d H ∩ G ⊆ f ⁻¹' highPrefix y b d (H-1) := by
    rintro x ⟨⟨p,i,hi,hp⟩,hx⟩
    refine ⟨reversePath p,n-i,Nat.sub_le _ _,?_⟩
    have hscore := suffix_reverse_score p x b d i hi
    change H-1 < prefixScore (fun v => x (reflectSite y v)) b d (reversePath p) (n-i)
    linarith only [hscore,hp,(hx (vertex p n)).2,(hx (vertex p i)).1]
  rw [he,← hf.measureReal_preimage (highPrefix_measurable y b d (H-1)).nullMeasurableSet]
  exact measureReal_mono hsub

#print axioms high_suffix_le_prefix
end KpzJumpAudit.FiniteLPP
