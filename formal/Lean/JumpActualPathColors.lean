import JumpActualFrontier
import JumpPathPrefixes

noncomputable section
open Classical LPP
namespace KpzJumpAudit

def actualLeft (ω : Site→ℝ) (p : ℝ) (r u : ℤ) (v : Site) : Prop :=
  v.1<actualFrontier ω p r u (layer v)

theorem actualLeft_score (ω : Site→ℝ) (p : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (v : Site) (hv : actualLeft ω p r u v) :
    pricedPathScore ω p (rightSource r u) v≤pricedPathScore ω 0 0 v := by
  have H := (actualFrontier_valid ω p r u (layer v) hr hu).1 v.1 hv
  simpa [antidiagScore] using H

theorem actualRight_score (ω : Site→ℝ) (p : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (v : Site) (hv : ¬actualLeft ω p r u v) :
    pricedPathScore ω 0 0 v < pricedPathScore ω p (rightSource r u) v ∨
      (pricedPathScore ω 0 0 v=⊥ ∧ pricedPathScore ω p (rightSource r u) v=⊥) := by
  have H := (actualFrontier_valid ω p r u (layer v) hr hu).2 v.1 (le_of_not_gt hv)
  simpa [antidiagScore] using H

theorem pathVertex_reachable {a b : Site} (π : LPP.Path a b) (n : ℕ) (hn : n≤π.length) :
    a≤pathVertex π n := by
  obtain ⟨ρ,_,_⟩ := pathVertex_split π n hn
  exact ρ.le

theorem optimumA_right_persists (ω : Site→ℝ) (p : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (z : Site)
    (π : LPP.Path 0 z) (hπ : π.IsGeodesic ω) (n : ℕ) (hn : n<π.length)
    (hR : ¬actualLeft ω p r u (pathVertex π n)) :
    ¬actualLeft ω p r u (pathVertex π (n+1)) := by
  let a := pathVertex π n
  let b := pathVertex π (n+1)
  have hrch := pathVertex_reachable π n hn.le
  have hne : pricedPathScore ω 0 0 a≠⊥ := by simp [a,pricedPathScore,hrch]
  have h := (actualRight_score ω p r u hr hu a hR).resolve_right (fun H=>hne H.1)
  have hi := pathVertex_adjacent_optimal ω 0 π hπ n hn
  have hs := predecessor_score_le ω p (rightSource r u) a b (pathVertex_step π n hn)
  have hadd := WithBot.add_lt_add_right (z:=(ω a:Score)) (by simp) h
  intro hl
  have hh := actualLeft_score ω p r u hr hu b hl
  change pricedPathScore ω 0 0 b=pricedPathScore ω 0 0 a+(ω a:Score) at hi
  rw [←hi] at hadd
  exact (not_lt_of_ge hh) (hadd.trans_le hs)

theorem optimumC_left_persists (ω : Site→ℝ) (p : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (z : Site)
    (π : LPP.Path (rightSource r u) z) (hπ : π.IsGeodesic ω) (n : ℕ) (hn : n<π.length)
    (hL : actualLeft ω p r u (pathVertex π n)) :
    actualLeft ω p r u (pathVertex π (n+1)) := by
  let a := pathVertex π n
  let b := pathVertex π (n+1)
  have h := actualLeft_score ω p r u hr hu a hL
  have hi := pathVertex_adjacent_optimal ω p π hπ n hn
  have hs := predecessor_score_le ω 0 0 a b (pathVertex_step π n hn)
  have hadd := add_le_add_left h (ω a:Score)
  by_contra hR
  have hrch := pathVertex_reachable π (n+1) (by omega)
  have hne : pricedPathScore ω p (rightSource r u) b≠⊥ := by simp [b,pricedPathScore,hrch]
  have hh := (actualRight_score ω p r u hr hu b hR).resolve_right (fun H=>hne H.2)
  change pricedPathScore ω p (rightSource r u) b=
    pricedPathScore ω p (rightSource r u) a+(ω a:Score) at hi
  exact (not_lt_of_ge ((hi ▸ hadd).trans hs)) hh

theorem optimumA_to_left_all_left (ω : Site→ℝ) (p : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (z : Site) (π : LPP.Path 0 z) (hπ : π.IsGeodesic ω)
    (hL : actualLeft ω p r u z) :
    ∀ n≤π.length, actualLeft ω p r u (pathVertex π n) := by
  intro n hn
  by_contra hR
  have H : ∀ k, n+k≤π.length→¬actualLeft ω p r u (pathVertex π (n+k)) := by
    intro k
    induction k with
    | zero => simpa using (fun (_ : n≤π.length)=>hR)
    | succ k ih =>
      intro hk
      have H' := optimumA_right_persists ω p r u hr hu z π hπ (n+k) (by omega) (ih (by omega))
      simpa [Nat.add_assoc] using H'
  have hh := H (π.length-n) (by omega)
  rw [show n+(π.length-n)=π.length by omega,pathVertex_end] at hh
  exact hh hL

theorem optimumC_to_right_all_right (ω : Site→ℝ) (p : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (z : Site) (π : LPP.Path (rightSource r u) z) (hπ : π.IsGeodesic ω)
    (hR : ¬actualLeft ω p r u z) :
    ∀ n≤π.length, ¬actualLeft ω p r u (pathVertex π n) := by
  intro n hn hL
  have H : ∀ k, n+k≤π.length→actualLeft ω p r u (pathVertex π (n+k)) := by
    intro k
    induction k with
    | zero => simpa using (fun (_ : n≤π.length)=>hL)
    | succ k ih =>
      intro hk
      have H' := optimumC_left_persists ω p r u hr hu z π hπ (n+k) (by omega) (ih (by omega))
      simpa [Nat.add_assoc] using H'
  have hh := H (π.length-n) (by omega)
  rw [show n+(π.length-n)=π.length by omega,pathVertex_end] at hh
  exact hR hh

theorem actual_switch_is_vertical (ω : Site→ℝ) (p : ℝ) (r u : ℤ) {a b : Site}
    (s : Step a b) (ha : ¬actualLeft ω p r u a) (hb : actualLeft ω p r u b) : b=north a := by
  rcases s with h|h
  · have hfst : b.1=a.1+1 := by rw [h];rfl
    have htime : layer b=layer a+1 := Step.layer_eq (Or.inl h : Step a b)
    have hi := actualFrontier_inc ω p r u (layer a)
    unfold actualLeft at ha hb
    rw [hfst,htime] at hb
    omega
  · exact h

theorem rightSource_starts_right (ω : Site→ℝ) (p : ℝ) (r u : ℤ) :
    ¬actualLeft ω p r u (rightSource r u) := by
  unfold actualLeft actualFrontier
  have hh := (core_layer_ge_sources r u).2
  rw [show (layer (rightSource r u)-firstCommon r u).toNat=0 by omega]
  change ¬r<r
  exact lt_irrefl _

theorem optimumC_to_left_has_switch (ω : Site→ℝ) (p : ℝ) (r u : ℤ)
    (hr : 0<r) (hu : 0<u) (z : Site) (π : LPP.Path (rightSource r u) z)
    (hπ : π.IsGeodesic ω) (hL : actualLeft ω p r u z) :
    ∃ n<π.length,
      (∀ k≤n,¬actualLeft ω p r u (pathVertex π k)) ∧
      (∀ k, n<k→k≤π.length→actualLeft ω p r u (pathVertex π k)) ∧
      pathVertex π (n+1)=north (pathVertex π n) := by
  let P (n : ℕ) := n≤π.length ∧ actualLeft ω p r u (pathVertex π n)
  have he : ∃ n,P n := ⟨π.length,le_rfl,by simpa only [pathVertex_end] using hL⟩
  let k := Nat.find he
  have hk : P k := Nat.find_spec he
  have hk0 : 0<k := by
    by_contra! h
    have H : k=0 := by omega
    have hh := hk.2
    rw [H,pathVertex_start] at hh
    exact rightSource_starts_right ω p r u hh
  let n := k-1
  have hn : n<π.length := by have H := hk.1; omega
  have hnk : n+1=k := by omega
  have hR : ∀ j≤n,¬actualLeft ω p r u (pathVertex π j) := by
    intro j hj H
    exact Nat.find_min he (show j<k by omega) ⟨by omega,H⟩
  have hL' : ∀ j,n<j→j≤π.length→actualLeft ω p r u (pathVertex π j) := by
    intro j hj hj'
    have H : ∀ m,k+m≤π.length→actualLeft ω p r u (pathVertex π (k+m)) := by
      intro m
      induction m with
      | zero => simpa using (fun (_ : k≤π.length)=>hk.2)
      | succ m ih =>
        intro hm
        have hh := optimumC_left_persists ω p r u hr hu z π hπ (k+m) (by omega) (ih (by omega))
        simpa [Nat.add_assoc] using hh
    have hh := H (j-k) (by omega)
    rwa [show k+(j-k)=j by omega] at hh
  exact ⟨n,hn,hR,hL',actual_switch_is_vertical ω p r u (pathVertex_step π n hn)
    (hR n le_rfl) (hL' (n+1) (by omega) (by omega))⟩

#print axioms optimumA_to_left_all_left
#print axioms optimumC_to_right_all_right
#print axioms actual_switch_is_vertical
#print axioms optimumC_to_left_has_switch
end KpzJumpAudit
