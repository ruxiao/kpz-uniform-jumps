import JumpFreeConcat
import LPP.Shape.Limit

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def latticeSite {n : ℕ} (v : Site n) : LPP.Site :=
  LPP.site (v.2.val:ℤ) (v.1.val:ℤ)

theorem latticeSite_inj (n : ℕ) : Function.Injective (@latticeSite n) := by
  intro a b h
  apply Prod.ext <;> apply Fin.ext
  · have hh := congrArg LPP.layer h
    simp [latticeSite] at hh
    exact_mod_cast hh
  · have hh := congrArg Prod.fst h
    change (a.2.val:ℤ)=(b.2.val:ℤ) at hh
    exact_mod_cast hh

def latticeRead (n : ℕ) (ω : LPP.Site → ℝ) (v : Site n) : ℝᵒᵈ :=
  OrderDual.toDual (ω (latticeSite v))

theorem latticeRead_law (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (latticeRead n) (LPP.iid μ)
      (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))) := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _,?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (latticeSite_inj n)

def atStep : {x y : LPP.Site} → LPP.Path x y → ℕ → LPP.Site
  | _,_,.nil x,_ => x
  | x,_,.cons _ _,0 => x
  | _,_,.cons _ p,i+1 => atStep p i

theorem atStep_zero {x y : LPP.Site} (p : LPP.Path x y) : atStep p 0=x := by
  cases p <;> rfl

theorem atStep_end {x y : LPP.Site} (p : LPP.Path x y) : atStep p p.length=y := by
  induction p with
  | nil => rfl
  | cons e p ih => exact ih

theorem atStep_step {x y : LPP.Site} (p : LPP.Path x y) (i : ℕ) (hi : i<p.length) :
    LPP.Step (atStep p i) (atStep p (i+1)) := by
  induction p generalizing i with
  | nil => simp [LPP.Path.length] at hi
  | cons e p ih =>
    cases i with
    | zero => simpa only [atStep,atStep_zero] using e
    | succ i => exact ih i (by simpa only [LPP.Path.length,Nat.succ_eq_add_one,add_lt_add_iff_right] using hi)

theorem atStep_layer {x y : LPP.Site} (p : LPP.Path x y) (i : ℕ) (hi : i≤p.length) :
    LPP.layer (atStep p i)=LPP.layer x+i := by
  induction i with
  | zero => simp [atStep_zero]
  | succ i ih =>
    rw [(atStep_step p i (by omega)).layer_eq,ih (by omega)]
    push_cast; ring

theorem atStep_bounds {x y : LPP.Site} (p : LPP.Path x y) (i : ℕ) :
    x≤atStep p i ∧ atStep p i≤y := by
  induction p generalizing i with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e p ih =>
    cases i with
    | zero => exact ⟨le_rfl,e.le.trans p.le⟩
    | succ i => exact ⟨e.le.trans (ih i).1,(ih i).2⟩

theorem upstream_arrival_sum {x y : LPP.Site} (p : LPP.Path x y) (ω : LPP.Site → ℝ) :
    p.arrival ω=∑ i ∈ Finset.range p.length,ω (atStep p (i+1)) := by
  induction p with
  | nil => simp [LPP.Path.length]
  | cons e p ih =>
    rw [LPP.Path.arrival_cons,ih,LPP.Path.length,Finset.sum_range_succ']
    simp only [atStep,atStep_zero]
    ring

def latticeEndpoint (n : ℕ) (y : Fin (n+1)) : LPP.Site := LPP.site (y.val:ℤ) (n:ℤ)

theorem latticeEndpoint_nonneg (n : ℕ) (y : Fin (n+1)) : 0≤latticeEndpoint n y := by
  constructor
  · change 0≤(y.val:ℤ); exact_mod_cast (Nat.zero_le y.val)
  · change 0≤(n:ℤ)-y.val
    omega

theorem upstream_length (n : ℕ) (y : Fin (n+1)) (p : LPP.Path 0 (latticeEndpoint n y)) :
    p.length=n := by
  have h := p.length_eq
  change (p.length:ℤ)=LPP.layer (LPP.site (y.val:ℤ) (n:ℤ))-LPP.layer 0 at h
  rw [LPP.layer_site] at h
  simp [LPP.layer] at h
  omega

def toFinitePath (n : ℕ) (y : Fin (n+1)) (p : LPP.Path 0 (latticeEndpoint n y)) : Path n y := by
  let f (i : Fin (n+1)) : Fin (n+1) :=
    ⟨(atStep p i.val).1.toNat,by
      have h := (atStep_bounds p i.val).2.1
      change (atStep p i.val).1≤(y.val:ℤ) at h
      omega⟩
  refine ⟨f,?_,?_,?_⟩
  · apply Fin.ext
    simp [f,atStep_zero]
  · apply Fin.ext
    have he : atStep p n=latticeEndpoint n y := by simpa only [upstream_length n y p] using atStep_end p
    change (atStep p n).1.toNat=y.val
    rw [he]
    simp [latticeEndpoint,LPP.site]
  · intro i
    have h := atStep_step p i.val (by rw [upstream_length];exact i.isLt)
    rcases h with h|h
    · have h := congrArg Prod.fst h
      change (atStep p (i.val+1)).1 = (atStep p i.val).1+1 at h
      have hn := (atStep_bounds p i.val).1.1
      change 0≤(atStep p i.val).1 at hn
      change (atStep p i.val).1.toNat≤(atStep p (i.val+1)).1.toNat ∧
        (atStep p (i.val+1)).1.toNat≤(atStep p i.val).1.toNat+1
      omega
    · have h := congrArg Prod.fst h
      change (atStep p (i.val+1)).1 = (atStep p i.val).1 at h
      change (atStep p i.val).1.toNat≤(atStep p (i.val+1)).1.toNat ∧
        (atStep p (i.val+1)).1.toNat≤(atStep p i.val).1.toNat+1
      omega

theorem toFinite_vertex (n : ℕ) (y : Fin (n+1)) (p : LPP.Path 0 (latticeEndpoint n y))
    (i : ℕ) (hi : i≤n) : latticeSite (vertex (toFinitePath n y p) i)=atStep p i := by
  have hn := (atStep_bounds p i).1.1
  change 0≤(atStep p i).1 at hn
  have hL := atStep_layer p i (by rwa [upstream_length])
  simp only [LPP.layer,Prod.fst_zero,Prod.snd_zero,add_zero,zero_add] at hL
  apply Prod.ext
  · change (((atStep p (min i n)).1.toNat:ℕ):ℤ)=(atStep p i).1
    rw [min_eq_left hi,Int.toNat_of_nonneg hn]
  · change ((min i n:ℕ):ℤ)-(((atStep p (min i n)).1.toNat:ℕ):ℤ)=(atStep p i).2
    rw [min_eq_left hi,Int.toNat_of_nonneg hn]
    omega

theorem upstream_le_finite (n : ℕ) (y : Fin (n+1)) (ω : LPP.Site → ℝ) (b d : ℝ) :
    LPP.arrival ω (latticeEndpoint_nonneg n y) - b*n-d*y.val ≤
      endpointScore y (latticeRead n ω) b d := by
  obtain ⟨p,hp⟩ := LPP.exists_arrival_geodesic ω (latticeEndpoint_nonneg n y)
  let q := toFinitePath n y p
  have hs := prefix_plane (latticeRead n ω) b d q n le_rfl
  have hsum := upstream_arrival_sum p ω
  rw [upstream_length] at hsum
  have he : (∑ i ∈ Finset.range n,OrderDual.ofDual (latticeRead n ω (vertex q (i+1))))=p.arrival ω := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i hi
    change ω (latticeSite (vertex q (i+1)))=_
    rw [toFinite_vertex n y p (i+1) (by have := Finset.mem_range.mp hi;omega)]
  have hy := vertex_after_end q n le_rfl
  rw [he,hy] at hs
  have hb : prefixScore (latticeRead n ω) b d q n≤endpointScore y (latticeRead n ω) b d :=
    (endpointScore_le_iff y (latticeRead n ω) b d _).mp le_rfl q
  rw [←hp]
  exact hs.symm ▸ hb

#print axioms upstream_le_finite
end KpzJumpAudit.FiniteLPP
