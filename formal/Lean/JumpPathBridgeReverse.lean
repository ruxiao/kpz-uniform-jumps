import JumpPathBridge

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem latticeStep {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) (hi : i<n) :
    LPP.Step (latticeSite (vertex p i)) (latticeSite (vertex p (i+1))) := by
  obtain ⟨h0,h1⟩ := vertex_step p i hi
  by_cases h : (vertex p (i+1)).2.val=(vertex p i).2.val
  · right
    apply Prod.ext
    · change ((vertex p (i+1)).2.val:ℤ)=((vertex p i).2.val:ℤ)
      exact_mod_cast h
    · unfold LPP.north latticeSite LPP.site
      change ((time n (i+1)).val:ℤ)-((vertex p (i+1)).2.val:ℤ)=
        ((time n i).val:ℤ)-((vertex p i).2.val:ℤ)+1
      rw [time_val (by omega),time_val hi.le,h]
      push_cast
      ring
  · have he : (vertex p (i+1)).2.val=(vertex p i).2.val+1 := by omega
    left
    apply Prod.ext
    · change ((vertex p (i+1)).2.val:ℤ)=((vertex p i).2.val:ℤ)+1
      exact_mod_cast he
    · unfold LPP.east latticeSite LPP.site
      change ((time n (i+1)).val:ℤ)-((vertex p (i+1)).2.val:ℤ)=
        ((time n i).val:ℤ)-((vertex p i).2.val:ℤ)
      rw [time_val (by omega),time_val hi.le,he]
      push_cast
      ring

def finiteGraphPrefix {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) (hi : i≤n) :
    LPP.Path (latticeSite (vertex p 0)) (latticeSite (vertex p i)) :=
  match i with
  | 0 => .nil _
  | i+1 => (finiteGraphPrefix p i (by omega)).append
      (.cons (latticeStep p i (by omega)) (.nil _))

theorem finiteGraph_arrival {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) (hi : i≤n)
    (ω : LPP.Site → ℝ) :
    (finiteGraphPrefix p i hi).arrival ω=∑ j ∈ Finset.range i,ω (latticeSite (vertex p (j+1))) := by
  induction i with
  | zero => simp [finiteGraphPrefix]
  | succ i ih =>
    rw [finiteGraphPrefix,LPP.Path.arrival_append,ih (by omega),LPP.Path.arrival_cons,LPP.Path.arrival_nil,
      Finset.sum_range_succ]
    ring

theorem lattice_start {n : ℕ} {y : Fin (n+1)} (p : Path n y) :
    latticeSite (vertex p 0)=0 := by
  apply Prod.ext
  · change ((vertex p 0).2.val:ℤ)=0
    rw [vertex_start_x];rfl
  · change ((time n 0).val:ℤ)-((vertex p 0).2.val:ℤ)=0
    rw [vertex_start_x,time_val (Nat.zero_le n)];norm_num

theorem lattice_end {n : ℕ} {y : Fin (n+1)} (p : Path n y) :
    latticeSite (vertex p n)=latticeEndpoint n y := by
  unfold latticeSite latticeEndpoint
  rw [vertex_after_end p n le_rfl]
  change LPP.site (y.val:ℤ) ((time n n).val:ℤ)=_
  rw [time_val le_rfl]

theorem cast_path_arrival {x y x' y' : LPP.Site} (h0 : x=x') (h1 : y=y')
    (q : LPP.Path x y) (ω : LPP.Site → ℝ) :
    ((h0 ▸ h1 ▸ q : LPP.Path x' y')).arrival ω=q.arrival ω := by
  subst x';subst y';rfl

theorem finite_le_upstream (n : ℕ) (y : Fin (n+1)) (ω : LPP.Site → ℝ) (b d : ℝ) :
    endpointScore y (latticeRead n ω) b d ≤
      LPP.arrival ω (latticeEndpoint_nonneg n y)-b*n-d*y.val := by
  apply (endpointScore_le_iff y (latticeRead n ω) b d _).mpr
  intro p
  rw [prefix_plane _ _ _ _ _ le_rfl,vertex_after_end p n le_rfl]
  let q := finiteGraphPrefix p n le_rfl
  have hq : q.arrival ω≤LPP.arrival ω (latticeEndpoint_nonneg n y) := by
    let q' : LPP.Path 0 (latticeEndpoint n y) := (lattice_start p) ▸ (lattice_end p) ▸ q
    have he : q'.arrival ω=q.arrival ω := cast_path_arrival (lattice_start p) (lattice_end p) q ω
    rw [←he]
    exact q'.arrival_le ω
  rw [finiteGraph_arrival p n le_rfl] at hq
  exact sub_le_sub_right (sub_le_sub_right hq _) _

theorem endpointScore_eq_upstream (n : ℕ) (y : Fin (n+1)) (ω : LPP.Site → ℝ) (b d : ℝ) :
    endpointScore y (latticeRead n ω) b d =
      LPP.arrival ω (latticeEndpoint_nonneg n y)-b*n-d*y.val :=
  le_antisymm (finite_le_upstream n y ω b d) (upstream_le_finite n y ω b d)

#print axioms endpointScore_eq_upstream
end KpzJumpAudit.FiniteLPP
