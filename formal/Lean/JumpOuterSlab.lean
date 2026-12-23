import JumpOuterGeometry
import JumpVisitorTraceCount
import JumpJointPackingTransfer

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {ι : Type*} {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j))

/-- A finite slab certificate is eligible when a visiting path on the
same environment projects to it, including both boundary times. -/
def visitorSlab {N n u : ℕ} (T : ℕ) (v L U : ℝ) (z : SlabPath N n u) : Set Environment :=
  {ω | ∃ p ∈ visitorCandidates T L U, ω ∈ visitorEvent slope f T v L U p ∧ slabMatches z p}

theorem visitorSlab_measurable [Countable ι] {N n u : ℕ}
    (T : ℕ) (v L U : ℝ) (z : SlabPath N n u) :
    MeasurableSet (visitorSlab slope f T v L U z) := by
  have he : visitorSlab slope f T v L U z =
      ⋃ p ∈ (visitorCandidates T L U).filter (slabMatches z), visitorEvent slope f T v L U p := by
    ext ω
    simp only [visitorSlab, mem_ofPred_eq, mem_iUnion, Finset.mem_filter]
    exact exists_congr fun _ => ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
  rw [he]
  exact Finset.measurableSet_biUnion _ fun p _ => visitorEvent_measurable slope f T v L U p

theorem visitor_terminal_bounds {N T : ℕ} {v L U : ℝ} (hv : 0 ≤ v ∧ v ≤ 1)
    (hL : (T:ℝ) ≤ L) (hU : U + 3*(T:ℝ) ≤ N) (F : ℤ → Row) (x : ℤ)
    (h : traceVisits T v L U (forwardTrace F T x)) :
    (T:ℤ) ≤ x ∧ x + (T:ℤ) ≤ N := by
  obtain ⟨k,hk,hlo,hhi⟩ := h
  have h := backTrace_range F (T-k) T x
  let y := forwardTrace F T x k
  have hy : (y:ℝ) ≤ x := by exact_mod_cast h.1
  have hy' : (x:ℝ) ≤ (y:ℝ) + T := by
    have hh : x ≤ y + (T:ℤ) := by dsimp only [y,forwardTrace]; omega
    exact_mod_cast hh
  change L ≤ (y:ℝ) - v*k at hlo
  change (y:ℝ) - v*k ≤ U at hhi
  constructor
  · have hx : (T:ℝ) ≤ x := by
      linarith only [hL,hlo,hy,mul_nonneg hv.1 (Nat.cast_nonneg (α := ℝ) k)]
    exact_mod_cast hx
  · have hx : (x:ℝ) + T ≤ N := by
      linarith only [hU,hhi,hy',mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) k) hv.2,
        show (k:ℝ) ≤ T by exact_mod_cast hk]
    exact_mod_cast hx

theorem visitorOuter_le_joint [Countable ι] {N n u : ℕ}
    (T : ℕ) (v L U : ℝ) (hu : u+n ≤ T) (hv : 0 ≤ v ∧ v ≤ 1)
    (hL : (T:ℝ) ≤ L) (hU : U + 3*(T:ℝ) ≤ N) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, visitorOuter slope f T u (u+n) v L U ω ≤
      jointPackingCount (Finset.univ : Finset (SlabPath N n u)) (visitorSlab slope f T v L U) ω := by
  have hupdate : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ j t,
      (f j).profile t ω = update (fun i => ω (-(LPP.site i t))) ((f j).profile (t-1) ω) := by
    rw [ae_all_iff]
    exact fun j => actualTiltState_update (f j).law (f j).rep
  filter_upwards [hupdate] with ω hω
  let M := visitorOuter slope f T u (u+n) v L U ω
  by_cases hm : 0 < M
  · obtain ⟨S,hS,hcard,hEv,hdis⟩ := (packingMax_threshold (visitorCandidates T L U)
      (visitorEvent slope f T v L U) (fun p q => slabDisjoint p q u (u+n)) ω M hm).mp le_rfl
    have hs (p : ↥S) : ∃ z : SlabPath N n u, slabMatches z p.val := by
      obtain ⟨hvst,j,he⟩ := hEv p.val p.property
      rw [he] at hvst ⊢
      obtain ⟨hx,hx'⟩ := visitor_terminal_bounds hv hL hU _ _ hvst
      obtain ⟨x,heq⟩ : ∃ x : ℕ, (x:ℤ) = p.val T := ⟨(p.val T).toNat,by omega⟩
      rw [←heq]
      exact forwardTrace_slab_exists N u n T x hu (by omega) (by omega) ω _ (hω j)
    choose g hg using hs
    have inj : Function.Injective g := by
      intro p q he
      by_contra hne
      have hd := hdis p.val p.property q.val q.property (fun h => hne (Subtype.ext h))
      have hp := hg p 0 (by omega)
      rw [he] at hp
      exact hd (u+0) (by omega) (by omega) (hp.symm.trans (hg q 0 (by omega)))
    apply (packingMax_threshold _ _ slabPathDisjoint ω M hm).mpr
    refine ⟨Finset.univ.image g,Finset.subset_univ _,?_,?_,?_⟩
    · rwa [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
    · intro z hz
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨p.val,hS p.property,hEv p.val p.property,hg p⟩
    · intro z hz w hw hne
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hw
      exact slabMatches_disjoint (hg p) (hg q) (hdis p.val p.property q.val q.property
        (fun h => hne (congrArg g (Subtype.ext h))))
  · exact (Nat.eq_zero_of_not_pos hm).le.trans (Nat.zero_le _)

theorem visitorSlab_good {N n u : ℕ} (T : ℕ) (v L U b d h lo hi : ℝ)
    (hu : u+n≤T) (bad : Set Environment)
    (Hgood : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ω ∉ bad → ∀ (j : ι) (x : ℤ),
      let F := fun t => (f j).profile t ω
      let p := forwardTrace F T x
      traceVisits T v L U p →
        h ≤ actualTraceScore ω F b d n (↑(u+n:ℕ)) (p (u+n)) ∧
        ∀ t ≤ n, lo ≤ (p (u+t):ℝ) - v*((u:ℝ)+t) ∧ (p (u+t):ℝ) - v*((u:ℝ)+t) ≤ hi) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ω ∉ bad → ∀ z ∈ (Finset.univ : Finset (SlabPath N n u)),
      ω ∈ visitorSlab slope f T v L U z → actualRect N ω ∈ rectAdmissible b d v h lo hi z := by
  filter_upwards [Hgood] with ω hω
  rintro hbad z _ ⟨p,_,⟨hv,j,he⟩,hm⟩
  rw [he] at hv hm
  obtain ⟨hscore,hcorr⟩ := hω hbad j (p T) hv
  constructor
  · exact hscore.trans_eq (slabMatches_score hu ω _ _ b d z hm).symm
  · intro t ht
    have heq : (Seg.globalPos z.val.1 z.val.2 t : ℝ) =
        (forwardTrace (fun s => (f j).profile s ω) T (p T) (u+t) : ℝ) := by
      exact_mod_cast hm t ht
    have hc := hcorr t ht
    rw [←heq] at hc
    exact hc

#print axioms visitorSlab_measurable
#print axioms visitor_terminal_bounds
#print axioms visitorOuter_le_joint
#print axioms visitorSlab_good
end KpzJumpAudit.FiniteLPP
