import JumpActualPathSplice
import JumpActualConditionalGap

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory LPP LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

def margin (W : Site→ℝ) (p : ℝ) (C z : Site) : ℝ :=
  p+passageTo W C z-passageTo W 0 z

def twoPriced (W : Site→ℝ) (p : ℝ) (C z : Site) : ℝ :=
  max (passageTo W 0 z) (p+passageTo W C z)

theorem actualLeft_iff_margin (W : Site→ℝ) (p : ℝ) (r u : ℤ) (hr : 0<r) (hu : 0<u)
    (z : Site) (hA : (0:Site)≤z) (hC : rightSource r u≤z) :
    actualLeft W p r u z ↔ margin W p (rightSource r u) z≤0 := by
  constructor
  · intro h
    have H := actualLeft_score W p r u hr hu z h
    simp only [pricedPathScore,dite_eq_left hA,dite_eq_left hC,WithBot.coe_le_coe,zero_add] at H
    simp only [margin,passageTo,dite_eq_left hA,dite_eq_left hC]
    linarith
  · intro h
    by_contra hnot
    have H := (actualRight_score W p r u hr hu z hnot).resolve_right (fun H=>by
      simp [pricedPathScore,hA] at H)
    simp only [pricedPathScore,dite_eq_left hA,dite_eq_left hC,WithBot.coe_lt_coe,zero_add] at H
    simp only [margin,passageTo,dite_eq_left hA,dite_eq_left hC] at h
    linarith

theorem pathVertex_before_end {a b : Site} (π : LPP.Path a b) (i : ℕ) (hi : i<π.length) :
    layer (pathVertex π i)<layer b := by
  have h := pathVertex_layer π i hi.le
  have H := π.length_eq
  omega

theorem goodSwitch_long_sides (W : Site→ℝ) (p : ℝ) (r u : ℤ) (hr : 0<r) (hu : 0<u)
    (z : Site) (π : LPP.Path (rightSource r u) z) (n : ℕ)
    (h : goodSwitch p r u π n W) (hLz : actualLeft W p r u z) :
    (∀ i≤n,¬actualLeft W p r u (pathVertex π i)) ∧
    (∀ i, n < i → i ≤ π.length →actualLeft W p r u (pathVertex π i)) ∧
    pathVertex π (n+1)=north (pathVertex π n) := by
  obtain ⟨k,hk,hR,hL,hV⟩ := optimumC_to_left_has_switch W p r u hr hu z π h.2.1 hLz
  have he : n=k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact hR (n+1) (by omega) h.2.2.2
    · exact h.2.2.1 (hL n hgt h.1.le)
  subst he
  exact ⟨hR,hL,hV⟩

def finiteReadRule (ω W : Site→ℝ) (p : ℝ) (r u : ℤ) (z : Site) : Prop :=
  ∀ v, ((0:Site)≤v ∨ rightSource r u≤v) → layer v<layer z →
    W v=if actualLeft W p r u v then ω v else ω (v+down)

theorem finiteReadRule_actual (ω : Site→ℝ) (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (z : Site) (T : ℕ) (hTz : (T:ℤ)=layer z+u) :
    finiteReadRule ω (finiteCompetitionField p r u hr hu T ω) p r u z := by
  intro v hv ht
  have h := finiteCompetitionField_read p r u hr hu T ω v hv (by omega)
  have he : v-(0,1)=v+down := by ext <;> simp [down,sub_eq_add_neg]
  dsimp only at h
  rw [he] at h
  by_cases H : actualLeft (finiteCompetitionField p r u hr hu T ω) p r u v
  · rw [if_pos H]
    exact h.trans (if_pos (show v.1<actualFrontier (finiteCompetitionField p r u hr hu T ω) p r u (layer v) from H))
  · rw [if_neg H]
    exact h.trans (if_neg (show ¬v.1<actualFrontier (finiteCompetitionField p r u hr hu T ω) p r u (layer v) from H))

theorem actual_finite_left_gain (ω W : Site→ℝ) (p q : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (z : Site) (hA : (0:Site)≤z) (hC : rightSource r u≤z)
    (hread : finiteReadRule ω W p r u z) (hmargin : margin W p (rightSource r u) z≤0)
    (π : LPP.Path (rightSource r u) z) (n : ℕ) (hs : goodSwitch p r u π n W) :
    max 0 (ω (pathVertex π n)-q+margin W p (rightSource r u) z)≤
      twoPriced ω (p-q) (rightSource r u+down) z-twoPriced W p (rightSource r u) z := by
  let C := rightSource r u
  let M := twoPriced ω (p-q) (C+down) z
  have hL := (actualLeft_iff_margin W p r u hr hu z hA hC).2 hmargin
  obtain ⟨ρ,hρ⟩ := exists_geodesic W hA
  have hρ' : ρ.IsGeodesic W := hρ
  have hAleft := optimumA_to_left_all_left W p r u hr hu z ρ hρ' hL
  have heA : ρ.departure ω=ρ.departure W := by
    apply departure_congr_vertex
    intro i hi
    have he := hread _ (Or.inl (pathVertex_reachable ρ i hi.le)) (pathVertex_before_end ρ i hi)
    rw [if_pos (hAleft i hi.le)] at he
    exact he.symm
  have hMA : passageTo W 0 z≤M := by
    have h := ρ.departure_le ω
    rw [heA,hρ] at h
    exact (by simpa [passageTo,hA] using h : passageTo W 0 z≤passageTo ω 0 z).trans (le_max_left _ _)
  obtain ⟨hR,hL',hV⟩ := goodSwitch_long_sides W p r u hr hu z π n hs hL
  obtain ⟨σ,hσ⟩ := double_vertical_splice π W ω n hs.1
    (fun i hi=>by
      have hle : i<π.length := by have := hs.1; omega
      have h := hread _ (Or.inr (pathVertex_reachable π i hle.le)) (pathVertex_before_end π i hle)
      rwa [if_neg (hR i hi)] at h)
    (fun i hi hj=>by
      have h := hread _ (Or.inr (pathVertex_reachable π i hj.le)) (pathVertex_before_end π i hj)
      rwa [if_pos (hL' i hi hj.le)] at h)
    hV
  have hMC : p-q+(passageTo W C z+ω (pathVertex π n))≤M := by
    have h := σ.departure_le ω
    have hp : π.departure W=passage W hC := hs.2.1
    rw [hσ,hp] at h
    have H : passageTo W C z+ω (pathVertex π n)≤passageTo ω (C+down) z := by
      rw [passageTo,dite_eq_left (show C≤z from hC),passageTo,dite_eq_left σ.le]
      exact h
    exact (add_le_add_right H (p-q)).trans (le_max_right _ _)
  have heG : twoPriced W p C z=passageTo W 0 z := max_eq_left (by unfold margin at hmargin; linarith)
  rw [heG]
  exact max_le (by change 0≤M-passageTo W 0 z; linarith)
    (by change ω (pathVertex π n)-q+margin W p C z≤M-passageTo W 0 z; unfold margin; linarith)

theorem actual_finite_right_gain (ω W : Site→ℝ) (p q : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (z : Site) (hA : (0:Site)≤z) (hC : rightSource r u≤z)
    (hread : finiteReadRule ω W p r u z) (hmargin : 0<margin W p (rightSource r u) z) :
    twoPriced ω (p-q) (rightSource r u+down) z-
        twoPriced ω (p-q) (rightSource r u+down) (z+down)-q≤
      twoPriced ω (p-q) (rightSource r u+down) z-twoPriced W p (rightSource r u) z := by
  let C := rightSource r u
  have hR : ¬actualLeft W p r u z := fun h=>
    (not_le_of_gt hmargin) ((actualLeft_iff_margin W p r u hr hu z hA hC).1 h)
  obtain ⟨π,hπ⟩ := exists_geodesic W hC
  have hRall := optimumC_to_right_all_right W p r u hr hu z π hπ hR
  have hS := shift_all_right π W ω (fun i hi=>by
    have h := hread _ (Or.inr (pathVertex_reachable π i hi.le)) (pathVertex_before_end π i hi)
    rwa [if_neg (hRall i hi.le)] at h)
  let σ := π.shift down
  have hp : passageTo W C z≤passageTo ω (C+down) (z+down) := by
    have h := σ.departure_le ω
    change (π.shift down).departure ω≤passage ω σ.le at h
    rw [hS,hπ] at h
    rw [passageTo,dite_eq_left (show C≤z from hC),passageTo,dite_eq_left σ.le]
    exact h
  have hM : p-q+passageTo W C z≤twoPriced ω (p-q) (C+down) (z+down) :=
    (add_le_add_right hp (p-q)).trans (le_max_right _ _)
  have he : twoPriced W p C z=p+passageTo W C z :=
    max_eq_right (by unfold margin at hmargin; linarith)
  rw [he]
  linarith

#print axioms actual_finite_left_gain
#print axioms actual_finite_right_gain
end KpzJumpAudit
