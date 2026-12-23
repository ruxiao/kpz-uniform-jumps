import JumpPrefixStop

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem vertex_start_x {n : ℕ} {y : Fin (n+1)} (p : Path n y) :
    (vertex p 0).2.val = 0 := by simp [vertex,time,p.property.1]

theorem vertex_x_le_time {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) (hi : i ≤ n) :
    (vertex p i).2.val ≤ i := by
  induction i with
  | zero => simp [vertex_start_x]
  | succ i ih =>
    have hi' : i < n := Nat.lt_of_succ_le hi
    have h := (vertex_step p i hi').2
    exact h.trans (Nat.add_le_add_right (ih hi'.le) 1)

def translateSite (n t x h : ℕ) (ht : t+h ≤ n) (hx : x+h ≤ n) (v : Site h) : Site n :=
  (⟨t+v.1.val,by omega⟩,⟨x+v.2.val,by omega⟩)

theorem translate_injective (n t x h : ℕ) (ht : t+h ≤ n) (hx : x+h ≤ n) :
    Function.Injective (translateSite n t x h ht hx) := by
  intro a b he
  apply Prod.ext <;> apply Fin.ext
  · have hh := congrArg (fun v : Site n => v.1.val) he
    simp only [translateSite] at hh
    omega
  · have hh := congrArg (fun v : Site n => v.2.val) he
    simp only [translateSite] at hh
    omega

def appendFun {n h : ℕ} {y : Fin (n+1)} {z : Fin (h+1)}
    (p : Path n y) (q : Path h z) (t : ℕ)
    (hx : (vertex p t).2.val+h ≤ n) (i : Fin (n+1)) : Fin (n+1) :=
  if i.val ≤ t then p.val i else
    ⟨(vertex p t).2.val+(vertex q (i.val-t)).2.val,by
      have hh := (vertex q (i.val-t)).2.isLt
      omega⟩

theorem appendFun_left {n h : ℕ} {y : Fin (n+1)} {z : Fin (h+1)}
    (p : Path n y) (q : Path h z) (t : ℕ) (hx : (vertex p t).2.val+h ≤ n)
    (i : Fin (n+1)) (hi : i.val ≤ t) :
    appendFun p q t hx i = p.val i := by simp [appendFun,hi]

theorem appendFun_right {n h : ℕ} {y : Fin (n+1)} {z : Fin (h+1)}
    (p : Path n y) (q : Path h z) (t : ℕ) (hx : (vertex p t).2.val+h ≤ n)
    (i : Fin (n+1)) (hi : t ≤ i.val) :
    (appendFun p q t hx i).val = (vertex p t).2.val+(vertex q (i.val-t)).2.val := by
  rcases lt_or_eq_of_le hi with hlt | he
  · simp [appendFun,not_le_of_gt hlt]
  · have ht : t ≤ n := he.trans_le (Nat.le_of_lt_succ i.isLt)
    have hit : time n t = i := Fin.ext (by rw [time_val ht,he])
    have hsub : i.val - t = 0 := by omega
    rw [appendFun_left p q t hx i (by omega),hsub,vertex_start_x,add_zero]
    simp [vertex,hit]

def appendEndpoint {n h : ℕ} {y : Fin (n+1)} {z : Fin (h+1)}
    (p : Path n y) (t : ℕ) (hx : (vertex p t).2.val+h ≤ n) : Fin (n+1) :=
  ⟨(vertex p t).2.val+z.val,by omega⟩

/-- A shorter local path, translated to the endpoint of a prefix, extends
that prefix by exactly h steps. -/
def appendPath {n h : ℕ} {y : Fin (n+1)} {z : Fin (h+1)}
    (p : Path n y) (q : Path h z) (t : ℕ) (ht : t+h=n)
    (hx : (vertex p t).2.val+h ≤ n) : Path n (appendEndpoint (z := z) p t hx) := by
  refine ⟨appendFun p q t hx,?_,?_,?_⟩
  · rw [appendFun_left p q t hx 0 (Nat.zero_le _)]
    exact p.property.1
  · apply Fin.ext
    rw [appendFun_right p q t hx (Fin.last n) (by simp;omega)]
    have hlast : time h (n-t) = Fin.last h := Fin.ext (by simp [time];omega)
    simp [vertex,hlast,appendEndpoint,q.property.2.1]
  · intro i
    by_cases hi : i.val+1 ≤ t
    · rw [appendFun_left p q t hx (Fin.castSucc i) (by change i.val ≤ t; omega),
        appendFun_left p q t hx i.succ hi]
      exact p.property.2.2 i
    · have hit : t ≤ i.val := by omega
      rw [appendFun_right p q t hx (Fin.castSucc i) hit,
        appendFun_right p q t hx i.succ (by change t ≤ i.val+1;omega)]
      change (vertex p t).2.val+(vertex q (i.val-t)).2.val ≤
        (vertex p t).2.val+(vertex q (i.val+1-t)).2.val ∧
        (vertex p t).2.val+(vertex q (i.val+1-t)).2.val ≤
          (vertex p t).2.val+(vertex q (i.val-t)).2.val+1
      have hi' : i.val-t < h := by omega
      have he : i.val+1-t = i.val-t+1 := by omega
      rw [he]
      obtain ⟨h₁,h₂⟩ := vertex_step q (i.val-t) hi'
      omega

theorem append_vertex_at {n h : ℕ} {y : Fin (n+1)} {z : Fin (h+1)}
    (p : Path n y) (q : Path h z) (t : ℕ) (ht : t+h=n)
    (hx : (vertex p t).2.val+h ≤ n) :
    vertex (appendPath p q t ht hx) t = vertex p t := by
  have htle : t ≤ n := by omega
  have hh : (time n t).val ≤ t := by rw [time_val htle]
  simp [vertex,appendPath,appendFun_left p q t hx (time n t) hh]

theorem append_vertex_translate {n h : ℕ} {y : Fin (n+1)} {z : Fin (h+1)}
    (p : Path n y) (q : Path h z) (t : ℕ) (ht : t+h=n)
    (hx : (vertex p t).2.val+h ≤ n) (i : ℕ) (hi : i ≤ h) :
    vertex (appendPath p q t ht hx) (t+i) =
      translateSite n t (vertex p t).2.val h ht.le hx (vertex q i) := by
  have hti : t+i ≤ n := by omega
  apply Prod.ext <;> apply Fin.ext
  · change (time n (t+i)).val = t + (time h i).val
    rw [time_val hti,time_val hi]
  · change (appendFun p q t hx (time n (t+i))).val =
      (vertex p t).2.val+(vertex q i).2.val
    rw [appendFun_right p q t hx _ (by rw [time_val hti];omega),time_val hti]
    simp

theorem append_score_translate {n h : ℕ} {y : Fin (n+1)} {z : Fin (h+1)}
    (p : Path n y) (q : Path h z) (t : ℕ) (ht : t+h=n)
    (hx : (vertex p t).2.val+h ≤ n) (x : Site n → ℝᵒᵈ) (b d : ℝ) :
    prefixScore x b d (appendPath p q t ht hx) n -
      prefixScore x b d (appendPath p q t ht hx) t =
      prefixScore (fun v => x (translateSite n t (vertex p t).2.val h ht.le hx v)) b d q h := by
  rw [prefix_segment x b d _ t n (by omega),Finset.sum_Ico_eq_sum_range]
  have he : n-t=h := by omega
  rw [he]
  unfold prefixScore
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < h := Finset.mem_range.mp hi
  have ha : i+t = t+i := by omega
  have hb : i+t+1 = t+(i+1) := by omega
  unfold stepScore
  rw [show t+i+1=t+(i+1) by omega,
    append_vertex_translate p q t ht hx i hi'.le,
    append_vertex_translate p q t ht hx (i+1) (Nat.succ_le_of_lt hi')]
  simp [translateSite]

theorem endpoint_score_measurable {h : ℕ} (z : Fin (h+1)) (b d : ℝ) :
    Measurable (fun x : Site h → ℝᵒᵈ => endpointScore z x b d) := by
  unfold endpointScore
  convert Finset.measurable_sup' (s := (Finset.univ : Finset (Path h z)))
    ⟨horizontalFirst h z,Finset.mem_univ _⟩ (fun p _ => measurable_prefixScore p b d h) using 1
  funext x
  exact (Finset.sup'_apply (⟨horizontalFirst h z,Finset.mem_univ _⟩ : (Finset.univ : Finset (Path h z)).Nonempty) (fun p x => prefixScore x b d p h) x).symm

/-- Successful continuation probability follows from a preferred fixed
displacement on each smaller iid slab. Translation is a measure-preserving
restriction to fresh coordinates, with no assumption of independence
between adaptively chosen paths. -/
theorem continuation_of_preferred {n : ℕ} (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (b d R : ℝ) (hpreferred : ∀ h ≤ n, ∃ z : Fin (h+1),
      (1/2:ℝ) ≤ (Measure.infinitePi (fun _ : Site h => μ)).real
        {x | -R ≤ endpointScore z x b d}) (j : Cut n) :
    (1/2:ℝ) ≤ (Measure.infinitePi (fun _ : Site n => μ)).real (continuationAt b d R j) := by
  classical
  by_cases hreach : ∃ y : Fin (n+1), ∃ p : Path n y, vertex p (cutLayer j) = ofLex j
  · obtain ⟨y,p,hp⟩ := hreach
    let t := cutLayer j
    let h := n-t
    have htle : t ≤ n := Nat.le_of_lt_succ (ofLex j).1.isLt
    have ht : t+h=n := by omega
    have hx : (vertex p t).2.val+h ≤ n := by
      have hh := vertex_x_le_time p t htle
      omega
    obtain ⟨z,hprob⟩ := hpreferred h (by omega)
    let e := translateSite n t (vertex p t).2.val h ht.le hx
    let f (x : Site n → ℝᵒᵈ) (v : Site h) := x (e v)
    have hf : MeasurePreserving f (Measure.infinitePi (fun _ : Site n => μ))
        (Measure.infinitePi (fun _ : Site h => μ)) :=
      ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
        Measure.map_infinitePi_infinitePi_of_inj (translate_injective n t _ h ht.le hx)⟩
    let E : Set (Site h → ℝᵒᵈ) := {x | -R ≤ endpointScore z x b d}
    have hmE : MeasurableSet E := measurableSet_le measurable_const (endpoint_score_measurable z b d)
    have hsub : f ⁻¹' E ⊆ continuationAt b d R j := by
      intro x hxE
      obtain ⟨q,hq⟩ := endpointScore_attained z (f x) b d
      have hscore : -R ≤ prefixScore (f x) b d q h :=
        (show -R ≤ endpointScore z (f x) b d from hxE).trans_eq hq
      unfold continuationAt
      rw [if_pos ⟨y,p,hp⟩]
      refine ⟨_,appendPath p q t ht hx,?_,?_⟩
      · exact (append_vertex_at p q t ht hx).trans hp
      · exact hscore.trans_eq (append_score_translate p q t ht hx x b d).symm
    change (1/2:ℝ) ≤ (Measure.infinitePi (fun _ : Site h => μ)).real E at hprob
    rw [← hf.measureReal_preimage hmE.nullMeasurableSet] at hprob
    exact hprob.trans (measureReal_mono hsub)
  · unfold continuationAt
    rw [if_neg hreach,probReal_univ]
    norm_num

#print axioms continuation_of_preferred
end KpzJumpAudit.FiniteLPP
