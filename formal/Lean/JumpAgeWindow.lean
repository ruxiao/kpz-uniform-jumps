import JumpLateChange
import JumpActualSplitCount

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

def ageWindow (B C : BusemannField) (l n : ℕ) : Set Environment :=
  ⋃ k ∈ Finset.Ico l n, receivedBirth B C k

theorem ageWindow_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C)
    (l n : ℕ) : MeasurableSet (ageWindow B C l n) :=
  Finset.measurableSet_biUnion _ fun k _ => receivedBirth_measurable B C hB hC k

theorem ageWindow_rate {Bm d e : ℝ} (f : UniformTilt Bm d) (g : UniformTilt Bm e)
    (hde : d ≤ e) (l n : ℕ) :
    (LPP.iid LPP.uniformWeights).real (ageWindow f.B g.B l n) =
    ∑ k ∈ Finset.Ico l n, (LPP.iid LPP.uniformWeights).real (actualBirthSurvival f.B g.B k) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.Ico l n)) (receivedBirth f.B g.B) :=
    fun _ _ _ _ h => receivedBirth_disjoint f.B g.B h
  unfold ageWindow
  rw [measureReal_biUnion_finset hd (fun i _ => receivedBirth_measurable _ _ f.rep.1 g.rep.1 i)]
  exact Finset.sum_congr rfl fun _ _ => receivedBirth_rate f g hde _

variable {ι J : Type*} {Bm : ℝ} (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j))
  [Fintype J] (lo hi : J → ι)

def ageCount (l n : ℕ) (ω : Environment) : ℕ :=
  (Finset.univ.filter fun j => ω ∈ ageWindow (f (lo j)).B (f (hi j)).B l n).card

theorem ageCount_measurable (l n : ℕ) : Measurable (ageCount slope f lo hi l n) := by
  exact measurable_active_stat Finset.univ
    (fun j => ageWindow (f (lo j)).B (f (hi j)).B l n)
    (fun j => ageWindow_measurable _ _ (f (lo j)).rep.1 (f (hi j)).rep.1 l n) Finset.card

theorem ageCount_le_middle [Countable ι]
    (hord : ∀ j, slope (lo j) ≤ slope (hi j))
    (hdis : ∀ i j, i ≠ j → slope (hi i) ≤ slope (lo j) ∨ slope (hi j) ≤ slope (lo i))
    (l m Y : ℕ) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (hY : 0 < Y) :
    let x := ⌈v * (↑(3*m:ℕ):ℝ)⌉
    let g := LPP.translate (-(LPP.site x (3*m:ℕ)))
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights,
      ageCount slope f lo hi l (2*m) (g ω) ≤ visitorMiddle slope f (3*m) m (2*m) v 0 Y ω := by
  intro x g
  let T := 3*m
  let M := LPP.iid LPP.uniformWeights
  have htr : ∀ᵐ ω ∂M, ∀ j n s y,
      backTrace (fun z=>(f j).profile z (g ω)) n s y + x =
      backTrace (fun z=>(f j).profile z ω) n (s+T) (y+x) := by
    rw [ae_all_iff]
    intro j
    exact actual_trace_shift (uniform_contact_interior (slope j)) (f j).buse x T
  have hupdate : ∀ᵐ ω ∂M, ∀ j t,
      (f j).profile t ω = update (fun i => ω (-(LPP.site i t))) ((f j).profile (t-1) ω) :=
    ae_all_iff.mpr fun j => actualTiltState_update (f j).law (f j).rep
  have horder : ∀ᵐ ω ∂M, ∀ i j, slope i ≤ slope j → ∀ t y,
      (f i).profile t ω (y+1) - (f i).profile t ω y ≤
      (f j).profile t ω (y+1) - (f j).profile t ω y :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun h =>
      actual_uniform_tilt_pair (f i) (f j) h
  filter_upwards [htr,hupdate,horder] with ω ht hu ho
  let F := fun j t => (f j).profile t ω
  let p := fun j => forwardTrace (F j) T x
  let w := fun k : ℕ => fun y => ω (-(LPP.site y ((k:ℤ)+1)))
  have hU (j : ι) (k : ℕ) (_ : k < T) : F j (↑(k+1:ℕ)) = update (w k) (F j k) := by
    simpa only [F,w,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hu j ((k:ℤ)+1)
  have hend (i : ι) : p i T = x := by simp [p,forwardTrace,backTrace]
  have hmono (i j : ι) (hij : slope i ≤ slope j) : p i m ≤ p j m := by
    apply backTrace_tilt_order
    intro t y
    simpa [F] using ho i j hij t (y-1)
  let S := Finset.univ.filter fun j => g ω ∈ ageWindow (f (lo j)).B (f (hi j)).B l (2*m)
  have hlt (j : J) (hj : j ∈ S) : p (lo j) m < p (hi j) m := by
    apply lt_of_le_of_ne (hmono _ _ (hord j))
    intro he
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hj).2
    have hkm := (Finset.mem_Ico.mp hk).2
    have hne := (receivedBirth_trace hk').2
    let a := T-(k+1)
    have H := commonRows_agree (fun t => F (lo j) t) (fun t => F (hi j) t) w
      (p (lo j)) (p (hi j)) T (hU _) (hU _) (forwardTrace_follows _ _ _) (forwardTrace_follows _ _ _)
      m T (by dsimp [T]; omega) le_rfl he ((hend _).trans (hend _).symm)
      a (by dsimp [a,T];omega) (by dsimp [a];omega)
    dsimp only [p,forwardTrace] at H
    rw [show T-a = k+1 by dsimp [T,a];omega] at H
    have h₁ := ht (lo j) (k+1) 0 0
    have h₂ := ht (hi j) (k+1) 0 0
    rw [zero_add,zero_add] at h₁ h₂
    exact hne (add_right_cancel (h₁.trans (H.trans h₂.symm)))
  let r := fun j => reverseTrace (p (lo j)) m (2*m)
  have hi' : Set.InjOn r ↑S := by
    intro i hi' j hj' he
    have he' := reverseTrace_eq_middle (p := p (lo i)) (q := p (lo j))
      (a:=m) (b:=2*m) (by omega) he m le_rfl (by omega)
    by_contra hn
    rcases hdis i j hn with h | h
    · exact (hlt i hi').not_ge ((hmono _ _ h).trans he'.ge)
    · exact (hlt j hj').not_ge ((hmono _ _ h).trans he'.le)
  change S.card ≤ _
  rw [← Finset.card_image_of_injOn hi']
  apply Finset.card_le_card
  intro q hq
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
  have hvst : traceVisits T v 0 Y (p (lo j)) := by
    refine ⟨T,le_rfl,?_⟩
    rw [hend]
    have h₁ : v*T ≤ (x:ℝ) := Int.le_ceil _
    have h₂ : (x:ℝ) < v*T+1 := Int.ceil_lt_add_one _
    have h₃ : (1:ℝ) ≤ Y := by exact_mod_cast hY
    constructor <;> linarith
  refine Finset.mem_image.mpr ⟨p (lo j),Finset.mem_filter.mpr ⟨?_,hvst,lo j,?_⟩,rfl⟩
  · exact forwardTrace_mem_candidates T _ _ _ hv _ _ hvst
  · change p (lo j) = forwardTrace (F (lo j)) T (p (lo j) T)
    rw [hend]

#print axioms ageWindow_rate
#print axioms ageCount_measurable
#print axioms ageCount_le_middle
end KpzJumpAudit.FiniteLPP
