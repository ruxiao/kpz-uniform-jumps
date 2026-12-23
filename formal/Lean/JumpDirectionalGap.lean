import LPP.Directional.Proposition
import LPP.Shape.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Set Real LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
namespace KpzJumpAudit

def planeDeficit (μ : Measure ℝ) [IsProbabilityMeasure μ] (p v : ℝ) :=
  price μ p + slope μ p*v-simplex μ v

theorem planeDeficit_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (p : ℝ) (hp : (∫ t,t ∂μ)<p) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    0≤planeDeficit μ p v := by
  have h := (intercept_max hμ (slope μ p)).2
    (show simplex μ v-slope μ p*v ∈ ((fun u=>simplex μ u-slope μ p*u) '' Icc (0:ℝ) 1) from ⟨v,hv,rfl⟩)
  rw [intercept_slope hμ hp] at h
  unfold planeDeficit
  linarith only [h]

/-- Every nonempty compact set separated from the supporting contact
interval has a strictly positive uniform shape gap. -/
theorem compact_deficit_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (p : ℝ) (hp : (∫ t,t ∂μ)<p) (S : Set ℝ) (hS : IsCompact S) (hne : S.Nonempty)
    (hsub : S⊆Icc (0:ℝ) 1) (hdis : Disjoint S (simplexContacts μ (slope μ p))) :
    ∃ δ : ℝ,0<δ ∧ ∀ v∈S,δ≤planeDeficit μ p v := by
  have hcont : ContinuousOn (planeDeficit μ p) S := by
    unfold planeDeficit
    exact ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
      ((continuousOn_simplex hμ).mono hsub))
  obtain ⟨v,hv,hmin⟩ := hS.exists_isMinOn hne hcont
  have hpos : 0<planeDeficit μ p v := by
    have hn := planeDeficit_nonneg μ hμ p hp v (hsub hv)
    by_contra! h
    have hzero : planeDeficit μ p v=0 := le_antisymm h hn
    have hc : v∈simplexContacts μ (slope μ p) := by
      refine ⟨hsub hv,?_⟩
      rw [intercept_slope hμ hp]
      unfold planeDeficit at hzero
      linarith only [hzero]
    exact (Set.disjoint_left.mp hdis hv hc)
  exact ⟨_,hpos,fun v hv => hmin hv⟩

/-- Finite antidiagonal displacement, n steps from a deterministic base. -/
def endpointAt (a : Site) (n : ℕ) (i : Fin (n+1)) : Site :=
  a + ((i.val:ℤ),((n-i.val:ℕ):ℤ))

theorem endpointAt_reachable (a : Site) (n : ℕ) (i : Fin (n+1)) : a≤endpointAt a n i := by
  unfold endpointAt
  exact le_add_of_nonneg_right (by constructor <;> positivity)

theorem endpointAt_layer (a : Site) (n : ℕ) (i : Fin (n+1)) :
    layer (endpointAt a n i)=layer a+n := by
  have hi : i.val≤n := by omega
  simp only [endpointAt,layer,Prod.fst_add,Prod.snd_add,Int.natCast_sub hi]
  ring

theorem mean_endpointAt_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (a : Site) (n : ℕ) (hn : 0<n) (i : Fin (n+1)) :
    meanPassage μ (endpointAt_reachable a n i) ≤ (n:ℝ)*simplex μ (i.val/(n:ℝ)) := by
  let u : Site := ((i.val:ℤ),((n-i.val:ℕ):ℤ))
  have hu : 0≤u := by constructor <;> positivity
  have hmean : meanPassage μ (endpointAt_reachable a n i)=meanPassage μ hu := by
    have H := meanPassage_translate μ a hu
    simpa [endpointAt,u,add_comm] using H
  have hG : meanPassage μ hu≤g μ hu := by
    simpa [expected] using expected_div_le_shape hμ hu (n:=1) one_ne_zero
  let v := (i.val:ℝ)/n
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hi : i.val≤n := by omega
  have hv : 0≤v ∧ v≤1 := ⟨by positivity,(div_le_one hnr).mpr (by exact_mod_cast hi)⟩
  have hhom := realShape_smul hμ (n:ℝ) hnr.le (v,1-v)
    (show (0:ℝ×ℝ)≤(v,1-v) from ⟨hv.1,sub_nonneg.mpr hv.2⟩)
  have he : (n:ℝ) • ((v,1-v):ℝ×ℝ)=((u.1:ℝ),(u.2:ℝ)) := by
    apply Prod.ext
    · simp [v,u,Prod.smul_mk,smul_eq_mul]
      field_simp
    · change (n:ℝ)*(1-v)=((↑(n-i.val):ℤ):ℝ)
      rw [Int.cast_natCast,Nat.cast_sub hi]
      unfold v
      field_simp
  rw [he,realShape_lattice hμ u hu] at hhom
  change g μ hu=(n:ℝ)*simplex μ v at hhom
  exact hmean.le.trans (hG.trans_eq hhom)

theorem endpointAt_eq_of_reachable (a z : Site) (n : ℕ) (haz : a≤z)
    (hl : layer z=layer a+n) : ∃ i : Fin (n+1), z=endpointAt a n i := by
  have hx : 0≤z.1-a.1 := sub_nonneg.mpr haz.1
  have hy : 0≤z.2-a.2 := sub_nonneg.mpr haz.2
  have hs : z.1-a.1+(z.2-a.2)=n := by unfold layer at hl;omega
  let j := (z.1-a.1).toNat
  have hj : (j:ℤ)=z.1-a.1 := Int.toNat_of_nonneg hx
  have hjn : j≤n := by omega
  refine ⟨⟨j,by omega⟩,?_⟩
  apply Prod.ext <;> simp only [endpointAt,Prod.fst_add,Prod.snd_add]
  · exact (by omega : z.1=a.1+(j:ℤ))
  · rw [Int.natCast_sub hjn]
    omega

#print axioms compact_deficit_gap
#print axioms mean_endpointAt_le
end KpzJumpAudit
