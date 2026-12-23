import JumpActualPathSplice
import LPP.LowerTail.Uniqueness

noncomputable section
open Classical LPP
namespace KpzJumpAudit

theorem geodesic_suffix {a b c : Site} (ω : Site→ℝ)
    (r : LPP.Path a b) (s : LPP.Path b c) (h : (r.append s).IsGeodesic ω) : s.IsGeodesic ω := by
  obtain ⟨s',hs'⟩ := exists_geodesic ω s.le
  have hp := (r.append s').departure_le ω
  have hineq : s.departure ω≤passage ω s.le := s.departure_le ω
  unfold LPP.Path.IsGeodesic at h ⊢
  rw [LPP.Path.departure_append] at h hp
  rw [hs',←h] at hp
  linarith

/-- A subpath between two specified time vertices of a geodesic is
itself a geodesic, with the same synchronized vertices. -/
theorem geodesic_fragment {a b : Site} (ω : Site→ℝ) (π : LPP.Path a b)
    (hπ : π.IsGeodesic ω) (t u : ℕ) (htu:t≤u) (hu:u≤π.length) :
    ∃ m : LPP.Path (pathVertex π t) (pathVertex π u),
      m.IsGeodesic ω ∧ ∀ k≤u-t,pathVertex m k=pathVertex π (t+k) := by
  obtain ⟨r,s,hsplit⟩ := pathVertex_split π t (htu.trans hu)
  have hl : r.length=t := by
    have h₁ := r.length_eq
    have h₂ := pathVertex_layer π t (htu.trans hu)
    omega
  have hsuf : s.IsGeodesic ω := geodesic_suffix ω r s (hsplit ▸ hπ)
  have hslen : u-t≤s.length := by
    have H := π.length_eq
    have Hs := s.length_eq
    have Ht := pathVertex_layer π t (htu.trans hu)
    omega
  obtain ⟨m,q,hmq⟩ := pathVertex_split s (u-t) hslen
  have hm : m.IsGeodesic ω := geodesic_prefix ω m q (hmq ▸ hsuf)
  have hmlen : m.length=u-t := by
    have h₁ := m.length_eq
    have h₂ := pathVertex_layer s (u-t) hslen
    omega
  have he : pathVertex s (u-t)=pathVertex π u := by
    calc
      _=pathVertex (r.append s) (r.length+(u-t)) := (pathVertex_append_right r s (u-t)).symm
      _=pathVertex π u := by rw [←hsplit,hl];congr 1;omega
  have H : ∃ m' : LPP.Path (pathVertex π t) (pathVertex s (u-t)),
      m'.IsGeodesic ω ∧ ∀ k≤u-t,pathVertex m' k=pathVertex π (t+k) := by
    refine ⟨m,hm,?_⟩
    intro k hk
    calc
      _=pathVertex (m.append q) k := (pathVertex_append_left m q k (by omega)).symm
      _=pathVertex s k := by rw [←hmq]
      _=pathVertex (r.append s) (r.length+k) := (pathVertex_append_right r s k).symm
      _=pathVertex π (t+k) := by rw [←hsplit,hl]
  rwa [he] at H

/-- Unique finite geodesics imply the two-meeting property for
any two geodesics starting on the same time layer. -/
theorem geodesics_agree_between_meetings {a b c d : Site} (ω : Site→ℝ)
    (huni : ∀ a b : Site,a≤b→∃! p : LPP.Path a b,p.IsGeodesic ω)
    (π : LPP.Path a b) (σ : LPP.Path c d) (hπ:π.IsGeodesic ω) (hσ:σ.IsGeodesic ω)
    (t u : ℕ) (htu:t≤u) (hub:u≤π.length) (hud:u≤σ.length)
    (ht:pathVertex π t=pathVertex σ t) (hu:pathVertex π u=pathVertex σ u) :
    ∀ k,t≤k→k≤u→pathVertex π k=pathVertex σ k := by
  obtain ⟨m,hm,hmp⟩ := geodesic_fragment ω π hπ t u htu hub
  have HS : ∃ q : LPP.Path (pathVertex π t) (pathVertex π u),
      q.IsGeodesic ω ∧ ∀ k≤u-t,pathVertex q k=pathVertex σ (t+k) := by
    rw [ht,hu]
    exact geodesic_fragment ω σ hσ t u htu hud
  obtain ⟨q,hq,hqp⟩ := HS
  obtain ⟨r,hr,hruniq⟩ := huni _ _ m.le
  have he : m=q := (hruniq m hm).trans (hruniq q hq).symm
  intro k hk₁ hk₂
  have h := hmp (k-t) (by omega)
  have h' := hqp (k-t) (by omega)
  rw [he] at h
  rw [show t+(k-t)=k by omega] at h h'
  exact h.symm.trans h'

#print axioms geodesic_fragment
#print axioms geodesics_agree_between_meetings
end KpzJumpAudit
