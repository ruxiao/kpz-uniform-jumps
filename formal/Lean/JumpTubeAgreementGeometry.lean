import JumpActualGeodesicPacking
import JumpActualTiltFamily
import JumpStationaryNoTies
import JumpActualBirthCopy
import JumpPairSqueeze

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Convexity of the tube in the reflected, layer-indexed coordinates. -/
def TubeConvex (C : Set LPP.Site) : Prop :=
  ∀ t i j k : ℤ, i ≤ j → j ≤ k → -(site i t) ∈ C → -(site k t) ∈ C → -(site j t) ∈ C

theorem TubeConvex.between {C : Set LPP.Site} (hc : TubeConvex C) {a x b : LPP.Site}
    (hl : LPP.layer a = LPP.layer x) (hr : LPP.layer b = LPP.layer x)
    (ha : a.1 ≤ x.1) (hb : x.1 ≤ b.1) (h₁ : a ∈ C) (h₂ : b ∈ C) : x ∈ C := by
  have he (u : LPP.Site) (h : LPP.layer u = LPP.layer x) :
      -(site (-u.1) (-LPP.layer x)) = u := by
    unfold LPP.layer at h ⊢
    ext <;> simp only [Prod.fst_neg,Prod.snd_neg,site] <;> omega
  rw [← he x rfl]
  exact hc _ (-b.1) _ (-a.1) (neg_le_neg hb) (neg_le_neg ha)
    (by rw [he b hr];exact h₂) (by rw [he a hl];exact h₁)

private theorem tube_integer_meet {p q : ℕ → ℤ}
    (hp : ∀ i, p i ≤ p (i+1) ∧ p (i+1) ≤ p i+1)
    (hq : ∀ i, q i ≤ q (i+1) ∧ q (i+1) ≤ q i+1)
    {i j : ℕ} (hij : i ≤ j) (hi : p i ≤ q i) (hj : q j ≤ p j) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ p k = q k := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨0,le_rfl,le_rfl,hi.antisymm hj⟩
  | succ j ih =>
    by_cases h : i = j+1
    · subst i
      exact ⟨_,le_rfl,le_rfl,hi.antisymm hj⟩
    by_cases hx : q j ≤ p j
    · obtain ⟨k,hk,hk',he⟩ := ih (by omega) hx
      exact ⟨k,hk,by omega,he⟩
    · have h₁ := (hp j).2
      have h₂ := (hq j).1
      exact ⟨_,hij,le_rfl,by omega⟩

def TubeUnique (ω : Environment) : Prop :=
  ∀ a b : LPP.Site, a ≤ b → ∃! p : LPP.Path a b, p.IsGeodesic ω

/-- A reversal in the interior would force meetings on both sides of
the reversed vertex. The intervening geodesic is unique. -/
theorem geodesic_fst_order {ω : Environment} (hu : TubeUnique ω)
    {a b c d : LPP.Site} (p : LPP.Path a b) (q : LPP.Path c d)
    (hp : p.IsGeodesic ω) (hq : q.IsGeodesic ω)
    (hl : LPP.layer a = LPP.layer c) (hl' : LPP.layer b = LPP.layer d)
    (ha : a.1 ≤ c.1) (hb : b.1 ≤ d.1) (k : ℕ) (hk : k ≤ p.length) :
    (pathVertex p k).1 ≤ (pathVertex q k).1 := by
  have hn : p.length = q.length := by
    have := p.length_eq
    have := q.length_eq
    omega
  by_contra! h
  have he : (pathVertex p p.length).1 ≤ (pathVertex q p.length).1 := by
    rw [pathVertex_end,hn,pathVertex_end]
    exact hb
  obtain ⟨i,_,hi,hei⟩ := tube_integer_meet (horizontal_path_step p) (horizontal_path_step q)
    (Nat.zero_le k) (show (pathVertex p 0).1 ≤ (pathVertex q 0).1 from ha) h.le
  obtain ⟨j,hj,hj',hej⟩ := tube_integer_meet (horizontal_path_step q) (horizontal_path_step p)
    hk h.le he
  have h₁ := synchronized_site_eq p q hl i (by omega) (by omega) hei
  have h₂ := synchronized_site_eq p q hl j hj' (by omega) hej.symm
  have H := geodesics_agree_between_meetings ω hu p q hp hq i j (by omega)
    hj' (by omega) h₁ h₂ k hi hj
  exact h.ne (congrArg Prod.fst H.symm)

theorem ray_path_vertices (s : State) (hu : ∀ x, Update x s) (a : LPP.Site) (n : ℕ) :
    ∃ p : LPP.Path a (ray s a n), p.departure (weights s) = increment s a (ray s a n) ∧
      ∀ k ≤ n, pathVertex p k = ray s a k := by
  induction n generalizing a with
  | zero =>
    refine ⟨LPP.Path.nil a,(sub_self _).symm,?_⟩
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    rfl
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih (nextSite s a)
    rw [show ray s a (n+1) = ray s (nextSite s a) n from Function.iterate_succ_apply _ _ _]
    refine ⟨LPP.Path.cons (next_step s a) p,?_,?_⟩
    · rw [LPP.Path.departure_cons,hp,← next_eq (hu a),increment_add]
    · intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        rw [show ray s a (k+1) = ray s (nextSite s a) k from Function.iterate_succ_apply _ _ _]
        exact he k (by omega)

theorem ray_geodesic_vertices (s : State) (hu : ∀ x, Update x s) (a : LPP.Site) (n : ℕ) :
    ∃ p : LPP.Path a (ray s a n), p.IsGeodesic (weights s) ∧
      ∀ k ≤ n, pathVertex p k = ray s a k := by
  obtain ⟨p,hp,he⟩ := ray_path_vertices s hu a n
  exact ⟨p,le_antisymm (p.departure_le _) ((passage_le_increment hu p.le).trans_eq hp.symm),he⟩

theorem departure_eq_on_tube {C : Set LPP.Site} {ω η : Environment} (hw : EqOn ω η C)
    {x y : LPP.Site} (p : LPP.Path x y) (hp : ∀ k < p.length, pathVertex p k ∈ C) :
    p.departure ω = p.departure η := by
  induction p with
  | nil => rfl
  | @cons x z y e p ih =>
    have hx : x ∈ C := hp 0 (by simp [LPP.Path.length])
    rw [LPP.Path.departure_cons,LPP.Path.departure_cons,hw hx]
    exact congrArg (_ + ·) (ih fun k hk => hp (k+1) (by simpa [LPP.Path.length] using hk))

#print axioms TubeConvex.between
#print axioms geodesic_fst_order
#print axioms ray_geodesic_vertices
#print axioms departure_eq_on_tube
end KpzJumpAudit.FiniteLPP
