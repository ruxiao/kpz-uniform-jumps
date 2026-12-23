import JumpActualPathColors
import JumpFrontierMeasurable

noncomputable section
open Classical MeasureTheory Set LPP
namespace KpzJumpAudit

theorem actualLeft_measurable (p : ℝ) (r u : ℤ) (v : Site) :
    MeasurableSet {ω | actualLeft ω p r u v} :=
  measurableSet_lt (measurable_const (a:=v.1))
    (actualFrontier_measurable id (fun w=>measurable_pi_apply w) p r u (layer v))

def goodSwitch {a z : Site} (p : ℝ) (r u : ℤ) (π : LPP.Path a z) (n : ℕ)
    (ω : Site→ℝ) : Prop :=
  n<π.length ∧ π.IsGeodesic ω ∧
    ¬actualLeft ω p r u (pathVertex π n) ∧ actualLeft ω p r u (pathVertex π (n+1))

theorem goodSwitch_measurable {a z : Site} (p : ℝ) (r u : ℤ) (π : LPP.Path a z) (n : ℕ) :
    MeasurableSet {ω | goodSwitch p r u π n ω} := by
  by_cases h : n<π.length
  · convert
      (measurableSet_isGeodesic π).inter
        ((actualLeft_measurable p r u (pathVertex π n)).compl.inter
          (actualLeft_measurable p r u (pathVertex π (n+1))))
      using 1
    ext ω
    simp [goodSwitch,h]
  · simp [goodSwitch,h]

theorem pathVertices_le_end {a b : Site} (π : LPP.Path a b) (n : ℕ) (hn : n≤π.length) :
    pathVertex π n≤b := by
  obtain ⟨_,ρ,_⟩ := pathVertex_split π n hn
  exact ρ.le

theorem actual_switch_select (p : ℝ) (r u : ℤ) (hr : 0<r) (hu : 0<u)
    (z : Site) (hz : rightSource r u≤z) :
    ∃ (J : ℕ) (sel : (Site→ℝ)→Fin J)
      (π : Fin J→LPP.Path (rightSource r u) z) (n : Fin J→ℕ),
      Measurable sel ∧ ∀ ω, actualLeft ω p r u z →
        goodSwitch p r u (π (sel ω)) (n (sel ω)) ω := by
  let C := rightSource r u
  letI : Fintype (LPP.Path C z) := Fintype.ofFinite _
  letI : Nonempty (LPP.Path C z) := LPP.Path.nonempty_iff.mpr hz
  let K := Fintype.card (LPP.Path C z)
  let e : Fin K ≃ LPP.Path C z := (Fintype.equivFin _).symm
  letI : Nonempty (Fin K) := e.nonempty
  let L := (layer z-layer C).toNat
  let equiv : Fin K × Fin (L+1) ≃ Fin (K*(L+1)) := finProdFinEquiv
  letI : Nonempty (Fin (K*(L+1))) := equiv.symm.nonempty
  let π (i : Fin (K*(L+1))) := e (equiv.symm i).1
  let n (i : Fin (K*(L+1))) := (equiv.symm i).2.val
  let f (ω : Site→ℝ) (i : Fin (K*(L+1))) : ℝ :=
    if goodSwitch p r u (π i) (n i) ω then 1 else 0
  refine ⟨K*(L+1),fun ω=>leastMax (f ω),π,n,leastMax_measurable f (fun i=>?_ ),?_⟩
  · exact Measurable.ite (goodSwitch_measurable p r u (π i) (n i)) measurable_const measurable_const
  intro ω hl
  obtain ⟨ρ,hρ⟩ := exists_geodesic ω hz
  have hp : ρ.IsGeodesic ω := hρ
  obtain ⟨k,hk,hR,hL,_⟩ := optimumC_to_left_has_switch ω p r u hr hu z ρ hp hl
  have hlen : ρ.length=L := by
    have h := ρ.length_eq
    change (ρ.length:ℤ)=layer z-layer C at h
    unfold L
    omega
  let j : Fin (L+1) := ⟨k,by omega⟩
  let i := equiv (e.symm ρ,j)
  have hpi : π i=ρ := by simp [π,i]
  have hni : n i=k := by simp [n,i,j]
  have hg : goodSwitch p r u (π i) (n i) ω := by
    rw [hpi,hni]
    exact ⟨hk,hp,hR k le_rfl,hL (k+1) (by omega) (by omega)⟩
  have H := leastMax_wins (f ω) i
  change (if goodSwitch p r u (π i) (n i) ω then (1:ℝ) else 0) ≤
    (if goodSwitch p r u (π (leastMax (f ω))) (n (leastMax (f ω))) ω then (1:ℝ) else 0) at H
  rw [if_pos hg] at H
  by_contra h
  rw [if_neg h] at H
  norm_num at H

#print axioms actual_switch_select
end KpzJumpAudit
