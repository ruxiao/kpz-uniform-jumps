import JumpLowerTail12

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Extend a shorter prefix by vertical steps. This is just a carrier
for appending an arbitrary translated suffix later. -/
def prefixExtendFun {m N : ℕ} {y : Fin (m+1)} (p : Path m y)
    (hm : m ≤ N) (i : Fin (N+1)) : Fin (N+1) :=
  ⟨(vertex p i.val).2.val,lt_of_lt_of_le (vertex p i.val).2.isLt (Nat.succ_le_succ hm)⟩

theorem vertex_after_end {m : ℕ} {y : Fin (m+1)} (p : Path m y) (i : ℕ) (hi : m ≤ i) :
    (vertex p i).2 = y := by
  have ht : time m i = Fin.last m := Fin.ext (by simp [time,min_eq_right hi])
  simp [vertex,ht,p.property.2.1]

def prefixExtend {m N : ℕ} {y : Fin (m+1)} (p : Path m y) (hm : m ≤ N) :
    Path N ⟨y.val,lt_of_lt_of_le y.isLt (Nat.succ_le_succ hm)⟩ := by
  refine ⟨prefixExtendFun p hm,?_,?_,?_⟩
  · apply Fin.ext
    exact vertex_start_x p
  · apply Fin.ext
    change (vertex p N).2.val = y.val
    exact congrArg (fun z : Fin (m+1) => z.val) (vertex_after_end p N hm)
  · intro i
    change (vertex p i.val).2.val ≤ (vertex p (i.val+1)).2.val ∧
      (vertex p (i.val+1)).2.val ≤ (vertex p i.val).2.val+1
    by_cases hi : i.val < m
    · exact vertex_step p i.val hi
    · have hh : m ≤ i.val := Nat.le_of_not_gt hi
      rw [vertex_after_end p i.val hh,vertex_after_end p (i.val+1) (by omega)]
      omega

theorem prefix_extend_vertex {m N : ℕ} {y : Fin (m+1)} (p : Path m y) (hm : m ≤ N)
    (i : ℕ) (hi : i ≤ m) :
    vertex (prefixExtend p hm) i =
      translateSite N 0 0 m (by simpa using hm) (by simpa using hm) (vertex p i) := by
  have hiN := hi.trans hm
  apply Prod.ext <;> apply Fin.ext
  · simp [vertex,translateSite,time,min_eq_left hi,min_eq_left hiN]
  · change (vertex p (time N i).val).2.val = 0+(vertex p i).2.val
    rw [time_val hiN,zero_add]

theorem prefix_extend_score {m N : ℕ} {y : Fin (m+1)}
    (p : Path m y) (hm : m ≤ N) (x : Site N → ℝᵒᵈ) (b d : ℝ) :
    prefixScore x b d (prefixExtend p hm) m =
      prefixScore (fun v => x (translateSite N 0 0 m (by simpa using hm) (by simpa using hm) v)) b d p m := by
  unfold prefixScore
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  unfold stepScore
  rw [prefix_extend_vertex p hm i hi'.le,prefix_extend_vertex p hm (i+1) (Nat.succ_le_of_lt hi')]
  simp [translateSite]

/-- LPP concatenation lower bound for any selected intermediate site. -/
theorem concat_free_ge (m n : ℕ) (y : Fin (m+1)) (x : Site (m+n) → ℝᵒᵈ) (b d : ℝ) :
    endpointScore y (fun v => x (translateSite (m+n) 0 0 m (by omega) (by omega) v)) b d +
      freeScore n (fun v => x (translateSite (m+n) m y.val n rfl.le (by omega) v)) b d ≤
      freeScore (m+n) x b d := by
  let xp := fun v : Site m => x (translateSite (m+n) 0 0 m (by omega) (by omega) v)
  let xq := fun v : Site n => x (translateSite (m+n) m y.val n rfl.le (by omega) v)
  obtain ⟨p,hp⟩ := endpointScore_attained y xp b d
  obtain ⟨z,hz⟩ := freeScore_attained n xq b d
  obtain ⟨q,hq⟩ := endpointScore_attained z xq b d
  let pe := prefixExtend p (by omega : m≤m+n)
  have hey : (vertex pe m).2.val = y.val := by
    have h := congrArg (fun v : Site (m+n) => v.2.val)
      (prefix_extend_vertex p (by omega : m≤m+n) m le_rfl)
    simpa [translateSite,vertex_after_end p m le_rfl,pe] using h
  have hx : (vertex pe m).2.val+n≤m+n := by rw [hey];omega
  let r := appendPath pe q m (rfl : m+n=m+n) hx
  have hleft : prefixScore x b d r m = prefixScore xp b d p m := by
    have hr : prefixScore x b d r m = prefixScore x b d pe m := by
      unfold prefixScore
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hvertex (j : ℕ) (hj : j ≤ m) : vertex r j = vertex pe j := by
        have ht : (time (m+n) j).val ≤ m := by rw [time_val (by omega : j≤m+n)]; exact hj
        simp [r,vertex,appendPath,appendFun_left pe q m hx _ ht]
      simp [stepScore,hvertex i hi'.le,hvertex (i+1) (Nat.succ_le_of_lt hi')]
    exact hr.trans (prefix_extend_score p (by omega : m≤m+n) x b d)
  have hright : prefixScore x b d r (m+n) - prefixScore x b d r m = prefixScore xq b d q n := by
    have h := append_score_translate pe q m (rfl : m+n=m+n) hx x b d
    change prefixScore x b d r (m+n) - prefixScore x b d r m = _ at h
    have hEnv : (fun v : Site n => x (translateSite (m+n) m (vertex pe m).2.val n rfl.le hx v)) = xq := by
      funext v
      congr 1
      apply Prod.ext <;> apply Fin.ext
      · rfl
      · simp [translateSite,hey,xq]
    rw [hEnv] at h
    exact h
  have hupper : prefixScore x b d r (m+n) ≤ freeScore (m+n) x b d :=
    (show prefixScore x b d r (m+n) ≤ endpointScore _ x b d from
      Finset.le_sup' (s := Finset.univ) (fun p => prefixScore x b d p (m+n)) (Finset.mem_univ r)).trans
      (freeScore_ge_endpoint _ x b d)
  change endpointScore y xp b d+freeScore n xq b d ≤ _
  linarith only [hp,hz,hq,hleft,hright,hupper]

#print axioms concat_free_ge
/-- Endpoint version of concatenation: concatenate optimal fixed
prefix and suffix. Both endpoint displacements add exactly. -/
theorem concat_endpoint_ge (m n : ℕ) (y : Fin (m+1)) (z : Fin (n+1))
    (x : Site (m+n) → ℝᵒᵈ) (b d : ℝ) :
    endpointScore y (fun v => x (translateSite (m+n) 0 0 m (by omega) (by omega) v)) b d +
      endpointScore z (fun v => x (translateSite (m+n) m y.val n rfl.le (by omega) v)) b d ≤
      endpointScore (⟨y.val+z.val,by omega⟩ : Fin (m+n+1)) x b d := by
  let xp := fun v : Site m => x (translateSite (m+n) 0 0 m (by omega) (by omega) v)
  let xq := fun v : Site n => x (translateSite (m+n) m y.val n rfl.le (by omega) v)
  obtain ⟨p,hp⟩ := endpointScore_attained y xp b d
  obtain ⟨q,hq⟩ := endpointScore_attained z xq b d
  let pe := prefixExtend p (by omega : m≤m+n)
  have hey : (vertex pe m).2.val = y.val := by
    have h := congrArg (fun v : Site (m+n) => v.2.val)
      (prefix_extend_vertex p (by omega : m≤m+n) m le_rfl)
    simpa [translateSite,vertex_after_end p m le_rfl,pe] using h
  have hx : (vertex pe m).2.val+n≤m+n := by rw [hey];omega
  let r := appendPath pe q m (rfl : m+n=m+n) hx
  have hleft : prefixScore x b d r m = prefixScore xp b d p m := by
    have hr : prefixScore x b d r m = prefixScore x b d pe m := by
      unfold prefixScore
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hvertex (j : ℕ) (hj : j ≤ m) : vertex r j = vertex pe j := by
        have ht : (time (m+n) j).val ≤ m := by rw [time_val (by omega : j≤m+n)]; exact hj
        simp [r,vertex,appendPath,appendFun_left pe q m hx _ ht]
      simp [stepScore,hvertex i hi'.le,hvertex (i+1) (Nat.succ_le_of_lt hi')]
    exact hr.trans (prefix_extend_score p (by omega : m≤m+n) x b d)
  have hright : prefixScore x b d r (m+n) - prefixScore x b d r m = prefixScore xq b d q n := by
    have h := append_score_translate pe q m (rfl : m+n=m+n) hx x b d
    change prefixScore x b d r (m+n) - prefixScore x b d r m = _ at h
    have hEnv : (fun v : Site n => x (translateSite (m+n) m (vertex pe m).2.val n rfl.le hx v)) = xq := by
      funext v
      congr 1
      apply Prod.ext <;> apply Fin.ext
      · rfl
      · simp [translateSite,hey]
    rw [hEnv] at h
    exact h
  have hend : appendEndpoint (z := z) pe m hx = (⟨y.val+z.val,by omega⟩ : Fin (m+n+1)) := by
    apply Fin.ext
    simp [appendEndpoint,hey]
  have hupper : prefixScore x b d r (m+n) ≤ endpointScore (appendEndpoint (z := z) pe m hx) x b d :=
    Finset.le_sup' (s := Finset.univ) (fun p => prefixScore x b d p (m+n)) (Finset.mem_univ r)
  have hval := congrArg (fun v : Fin (m+n+1) => endpointScore v x b d) hend
  change endpointScore y xp b d+endpointScore z xq b d ≤ _
  linarith only [hp,hq,hleft,hright,hupper,hval]

#print axioms concat_endpoint_ge
end KpzJumpAudit.FiniteLPP
