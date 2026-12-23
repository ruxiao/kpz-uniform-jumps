import JumpPathBellman
import LPP.Paths.Measurable

noncomputable section
open Classical MeasureTheory Set LPP
namespace KpzJumpAudit

variable {I Ω : Type*} [Fintype I] [Nonempty I] [LinearOrder I]

def winners (f : I→ℝ) : Finset I :=
  Finset.univ.filter (fun i=>∀ j,f j≤f i)

theorem winners_nonempty (f : I→ℝ) : (winners f).Nonempty := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  refine ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩⟩
  intro j
  rw [←he]
  exact Finset.le_sup' f (Finset.mem_univ j)

def leastMax (f : I→ℝ) : I := (winners f).min' (winners_nonempty f)

theorem leastMax_wins (f : I→ℝ) (i : I) : f i≤f (leastMax f) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (winners_nonempty f))).2 i

theorem leastMax_fiber (f : I→ℝ) (i : I) :
    leastMax f=i ↔ (∀ j,f j≤f i) ∧ (∀ j, j < i → ∃ k, f j < f k) := by
  constructor
  · intro he
    refine ⟨fun j=>he ▸ leastMax_wins f j,?_⟩
    intro j hj
    by_contra! h
    have H := Finset.min'_le (winners f) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact (not_le_of_gt hj) (he ▸ H)
  · rintro ⟨h1,h2⟩
    have hi : i∈winners f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩
    have H : leastMax f ≤ i := Finset.min'_le (winners f) i hi
    apply H.antisymm
    by_contra! h
    obtain ⟨k,hk⟩ := h2 _ h
    exact (not_lt_of_ge (leastMax_wins f k)) hk

theorem leastMax_measurable [MeasurableSpace Ω] [MeasurableSpace I]
    (f : Ω→I→ℝ) (hm : ∀ i,Measurable fun ω=>f ω i) :
    Measurable (fun ω=>leastMax (f ω)) := by
  apply measurable_to_countable'
  intro i
  have he : (fun ω=>leastMax (f ω)) ⁻¹' {i} =
      (⋂ j, {ω | f ω j≤f ω i}) ∩ (⋂ j, ⋂ (_ : j < i), ⋃ k, {ω | f ω j<f ω k}) := by
    ext ω
    simp [leastMax_fiber]
  rw [he]
  exact (MeasurableSet.iInter fun j=>measurableSet_le (hm j) (hm i)).inter
    (MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>MeasurableSet.iUnion fun k=>
      measurableSet_lt (hm j) (hm k))

theorem departure_eq_of_rectangle {a b : Site} (π : LPP.Path a b) (ω η : Site→ℝ)
    (h : ∀ v,a≤v→v≤b→layer v<layer b→ω v=η v) :
    π.departure ω=π.departure η := by
  induction π with
  | nil => rfl
  | @cons a x b s q ih =>
    rw [LPP.Path.departure_cons,LPP.Path.departure_cons,
      h a le_rfl (s.le.trans q.le) (by have h1:=s.layer_eq; have h2:=layer_mono q.le; omega),
      ih (fun v hv=>h v (s.le.trans hv))]

theorem geodesic_prefix {a b c : Site} (ω : Site→ℝ)
    (r : LPP.Path a b) (s : LPP.Path b c) (h : (r.append s).IsGeodesic ω) :
    r.IsGeodesic ω := by
  obtain ⟨r',hr'⟩ := exists_geodesic ω r.le
  have hp := (r'.append s).departure_le ω
  have hineq : r.departure ω≤passage ω r.le := r.departure_le ω
  unfold LPP.Path.IsGeodesic at h ⊢
  rw [LPP.Path.departure_append] at h hp
  rw [hr',←h] at hp
  linarith

/-- A maximizer is selected by a fixed enumeration, so it depends only
on the departure rectangle and its index is a measurable function. -/
theorem measurable_path_optimizer {Ω : Type*} [MeasurableSpace Ω] {a b : Site} (hab : a≤b)
    (W : Ω→Site→ℝ) (hm : ∀ v,layer a≤layer v→layer v<layer b→Measurable fun ω=>W ω v) :
    ∃ (N : ℕ) (e : Fin N ≃ LPP.Path a b) (j : Ω→Fin N), Measurable j ∧
       (∀ ω,(e (j ω)).IsGeodesic (W ω)) ∧
       (∀ ω η, (∀ v,a≤v→v≤b→layer v<layer b→W ω v=W η v)→j ω=j η) := by
  letI : Nonempty (LPP.Path a b) := LPP.Path.nonempty_iff.mpr hab
  letI : Fintype (LPP.Path a b) := Fintype.ofFinite _
  let N := Fintype.card (LPP.Path a b)
  let e : Fin N ≃ LPP.Path a b := (Fintype.equivFin _).symm
  letI : Nonempty (Fin N) := e.nonempty
  let F (ω : Ω) (i : Fin N) := (e i).departure (W ω)
  refine ⟨N,e,fun ω=>leastMax (F ω),leastMax_measurable F (fun i=>
    (e i).measurable_departure_of_layers hm),?_,?_⟩
  · intro ω
    obtain ⟨r,hr⟩ := exists_geodesic (W ω) hab
    have H := leastMax_wins (F ω) (e.symm r)
    change (e (e.symm r)).departure (W ω)≤_ at H
    rw [e.apply_symm_apply,hr] at H
    exact le_antisymm ((e (leastMax (F ω))).departure_le (W ω)) H
  · intro ω η h
    have H : F ω=F η := funext fun i=>departure_eq_of_rectangle (e i) (W ω) (W η) h
    exact congrArg leastMax H

#print axioms leastMax_measurable
#print axioms geodesic_prefix
#print axioms measurable_path_optimizer
end KpzJumpAudit
