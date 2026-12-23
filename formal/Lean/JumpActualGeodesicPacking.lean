import JumpGeodesicFragment
import JumpTwoPackingPathGeometry

noncomputable section
open Classical LPP
namespace KpzJumpAudit

theorem pathVertex_after_end {a b : Site} (π : LPP.Path a b) (t : ℕ) (ht:π.length≤t) :
    pathVertex π t=b := by
  induction π generalizing t with
  | nil=>cases t <;> rfl
  | cons e π ih=>
    cases t with
    | zero=>simp [LPP.Path.length] at ht
    | succ t=>exact ih t (by simpa [LPP.Path.length] using ht)

/-- Horizontal path coordinates take increments zero or one (and
are constant once the finite geodesic ends). -/
theorem horizontal_path_step {a b : Site} (π : LPP.Path a b) (t : ℕ) :
    (pathVertex π t).1≤(pathVertex π (t+1)).1 ∧
      (pathVertex π (t+1)).1≤(pathVertex π t).1+1 := by
  by_cases h:t<π.length
  · obtain hE|hN := pathVertex_step π t h
    · rw [hE];simp [east]
    · rw [hN];simp [north]
  · rw [pathVertex_after_end π t (by omega),pathVertex_after_end π (t+1) (by omega)]
    omega

theorem synchronized_site_eq {a b c d : Site} (π : LPP.Path a b) (σ : LPP.Path c d)
    (hLayer:layer a=layer c) (t : ℕ) (ht:t≤π.length) (hu:t≤σ.length)
    (he:(pathVertex π t).1=(pathVertex σ t).1) :
    pathVertex π t=pathVertex σ t := by
  have H := (pathVertex_layer π t ht).trans ((congrArg (fun z : ℤ=>z+(t:ℤ)) hLayer).trans (pathVertex_layer σ t hu).symm)
  unfold layer at H
  exact Prod.ext he (by omega)

/-- Actual finite geodesic representative family in a common time slab. -/
def IsGeodesicTrace (ω : Site→ℝ) (τ : ℤ) (n : ℕ) (p : ℕ→ℤ) : Prop :=
  ∃ a b : Site,∃ π : LPP.Path a b,layer a=τ ∧ π.length=n ∧ π.IsGeodesic ω ∧
    ∀ t,p t=(pathVertex π t).1

/-- The first assertion of Lemma 3.1 for actual geodesics, conditional
only on finite path uniqueness, which holds almost surely for the
actual iid Uniform weights by the prior public theorem. -/
theorem actual_geodesic_two_packing (ω : Site→ℝ)
    (huni : ∀ a b : Site,a≤b→∃! p : LPP.Path a b,p.IsGeodesic ω)
    (τ : ℤ) (S : Finset (ℕ→ℤ)) (a b n M₁ M₂ : ℕ) (hab:a≤b) (hbn:b≤n)
    (hgeo : ∀ p∈S,IsGeodesicTrace ω τ n p)
    (hdistinct : ∀ p∈S,∀ q∈S,(∀ v,a≤v→v≤b→p v=q v)→p=q)
    (hfirst : ∀ L : List (ℕ→ℤ),L.Pairwise (fun p q=>firstLeft p q a)→(∀ p∈L,p∈S)→L.length≤M₁)
    (hsecond : ∀ F : Finset (ℕ→ℤ),F⊆S→
      (∀ p∈F,∀ q∈F,p≠q→slabDisjoint p q b n)→F.card≤M₂) :
    S.card≤M₁*M₂ := by
  apply two_packing_middle_restrictions S a b n M₁ M₂ hab hbn _ _ hdistinct hfirst hsecond
  · intro p hp t
    obtain ⟨x,y,π,hτ,hLen,hπ,H⟩ := hgeo p hp
    rw [H t,H (t+1)]
    exact horizontal_path_step π t
  · intro p hp q hq t u ht hu hun hEq hEq' v hv₁ hv₂
    obtain ⟨x,y,π,hτ,hLen,hπ,Hp⟩ := hgeo p hp
    obtain ⟨z,w,σ,hτ',hLen',hσ,Hq⟩ := hgeo q hq
    have htu:t≤u := by omega
    have htmeet := synchronized_site_eq π σ (hτ.trans hτ'.symm) t (by omega) (by omega)
      (by rwa [Hp t,Hq t] at hEq)
    have humeet := synchronized_site_eq π σ (hτ.trans hτ'.symm) u (by omega) (by omega)
      (by rwa [Hp u,Hq u] at hEq')
    rw [Hp v,Hq v]
    exact congrArg Prod.fst (geodesics_agree_between_meetings ω huni π σ hπ hσ t u htu
      (by omega) (by omega) htmeet humeet v (by omega) (by omega))

#print axioms actual_geodesic_two_packing
end KpzJumpAudit
