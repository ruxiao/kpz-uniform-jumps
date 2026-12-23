import JumpSegmentWitness

noncomputable section
open Classical MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

/-- Every complete time slice of a long high path provides a witness
on the slice's arrival layers. BKR bounds joint high events even
without any appeal to independence of the chosen path. -/
theorem consecutive_window_high_probability {N : ℕ} (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (s m k : ℕ) (Q : ℕ→Segment N→Prop) (b d H δ : ℝ)
    (htime : ∀ j a,Q j a→Seg.startTime a=s+j*m ∧ Seg.len a=m)
    (hδ : 0≤δ)
    (hp : ∀ j<k,(Measure.infinitePi (fun _ : Site N=>μ)).real
       (segEvent N (Q j) b d H)≤δ) :
    (Measure.infinitePi (fun _ : Site N=>μ)).real
      {ω | ∀ j<k,ω∈segEvent N (Q j) b d H}≤δ^k := by
  let P := Measure.infinitePi (fun _ : Site N=>μ)
  let E := fun j=>segEvent N (Q j) b d H
  let L := List.ofFn (fun j : Fin k=>E j.val)
  have hL : ∀ F∈L,IsLowerSet F := by
    intro F hF
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hF
    exact segEvent_lower _ _ _ _
  have hm : ∀ F∈L,MeasurableSet F := by
    intro F hF
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hF
    exact segEvent_measurable _ _ _ _ _
  have hprod : (L.map P.real).prod≤δ^k := by
    have Hprod (j n : ℕ) (hj : j+n≤k) :
      (List.ofFn (fun r : Fin n=>P.real (E (j+r.val)))).prod≤δ^n := by
      induction n generalizing j with
      | zero => simp
      | succ n ih =>
        rw [List.ofFn_succ,List.prod_cons,pow_succ']
        have hhead : P.real (E j)≤δ := hp j (by omega)
        have htail := ih (j+1) (by omega)
        have hnn : 0≤(List.ofFn (fun r : Fin n=>P.real (E (j+1+r.val)))).prod :=
          List.prod_nonneg (fun x hx=>by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact measureReal_nonneg)
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using mul_le_mul hhead htail hnn hδ
    simpa [L,List.map_ofFn,Function.comp_def] using Hprod 0 k (by simp)
  refine (measureReal_mono (μ:=P) ?_).trans ((lowerEvents_multiBox_le (fun _ : Site N=>μ) hL hm).trans hprod)
  intro ω hω
  let U := fun j=>Finset.univ.filter (fun v : Site N=>s+j*m<layer v)
  have Hwit (j n : ℕ) (hj : j+n≤k) :
      ListWitness ω (List.ofFn (fun r : Fin n=>E (j+r.val))) (U j) := by
    induction n generalizing j with
    | zero => trivial
    | succ n ih =>
      obtain ⟨a,ha,hscore⟩ := hω j (by omega)
      obtain ⟨S,hS,hband⟩ := segEvent_arrival_certificate _ b d H ω a ha hscore
      have ha₀ : Seg.startTime a=s+j*m := (htime j a ha).1
      have ha₁ : Seg.len a=m := (htime j a ha).2
      have htail := ih (j+1) (by omega)
      rw [List.ofFn_succ]
      refine ⟨S,U (j+1),?_,?_,?_,hS,?_⟩
      · intro v hv
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        simpa [ha₀] using (hband v hv).1
      · intro v hv
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and] at hv ⊢
        rw [Nat.add_mul] at hv
        omega
      · apply Finset.disjoint_left.mpr
        intro v hv hv'
        have H := (hband v hv).2
        unfold Seg.endTime at H
        rw [ha₀,ha₁] at H
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and] at hv'
        rw [Nat.add_mul] at hv'
        omega
      · convert htail using 2
        simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  exact ⟨U 0,by simpa [L] using Hwit 0 k (by simp)⟩

#print axioms consecutive_window_high_probability
end KpzJumpAudit.FiniteLPP
