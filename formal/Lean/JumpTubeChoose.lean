import JumpTubeLocalize
import JumpTubeCutoff
import JumpTubeIndependentNonempty

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {a b : ℝ} (P : TubeScales (a-1) (b+1))

def tubePrice (B c : ℝ) : ℝ := 4*B*P.price/(c/8)^2

theorem tubePrice_pos {B c : ℝ} (hB : 0 < B) (hc : 0 < c) : 0 < tubePrice P B c := by
  have h := P.price_pos
  unfold tubePrice
  positivity

theorem tube_choose {d e : Icc a b} {m q g j : ℕ} {u c B z : ℝ}
    (hm : 2 ≤ m) (hq : 0 < q) (hg : 2 ≤ g) (hj : g ≤ j)
    (hc : 0 < c) (hu : 0 < u) (hB : 0 < B) (hz : 1 ≤ z)
    (hcost : P.price*q < (c/8)^2*(g:ℝ)^2)
    (hu' : u ≤ tubeA d m) (hgap : c/(8*u)*(j:ℝ) ≤ (d:ℝ)-e) :
    ∃ h : ℕ, 0 < h ∧ h ≤ m ∧ q*(P.T₀+1) ≤ h ∧
      2*P.K^4*q < ((d:ℝ)-e)^2 * tubeW d h ∧
      B*z*tubeW d h/tubeW d m ≤ tubePrice P B c * z * q / (j:ℝ)^2 := by
  have hj' : 0 < j := by omega
  have hz' := zero_lt_one.trans_le hz
  have hgap' : 0 < (d:ℝ)-e := lt_of_lt_of_le (by positivity) hgap
  have h₂ : (c/8)^2*(j:ℝ)^2 ≤ ((d:ℝ)-e)^2*tubeW d m := by
    unfold tubeW
    rw [← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = c/(8*u)*(j:ℝ)*u := by field_simp
      _ ≤ _ := by gcongr
  have hfit := hcost.trans_le ((show (c/8)^2*(g:ℝ)^2 ≤ (c/8)^2*(j:ℝ)^2 by gcongr).trans h₂)
  have hdn := tube_expand d.property
  have hen := tube_expand e.property
  obtain ⟨h,hh,h₁,hq',hs,h₃⟩ := P.cutoff hdn hgap' (by linarith [hdn.2,hen.1])
    (by omega : 0 < m) hq hfit
  refine ⟨h,hh,h₁,hq',hs,?_⟩
  apply (div_le_div_iff₀ (tubeW_pos _ _) (by positivity)).mpr
  unfold tubePrice
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hw := tubeW_pos d h
  have hw' := tubeW_pos d m
  calc
    _ = (B*z*tubeW d h)*((c/8)^2*(j:ℝ)^2) := by ring
    _ ≤ (B*z*tubeW d h)*(((d:ℝ)-e)^2*tubeW d m) := by gcongr
    _ = B*z*tubeW d m*(((d:ℝ)-e)^2*tubeW d h) := by ring
    _ ≤ B*z*tubeW d m*(4*P.price*q) := by gcongr
    _ = _ := by ring

theorem tube_select {N p m q g : ℕ} {R u c B z err : ℝ}
    (E : Fin N → Set Environment) (d : Fin N → Icc a b)
    (hm : 2 ≤ m) (hq : 0 < q) (hg : 2 ≤ g)
    (hc : 0 < c) (hu : 0 < u) (hB : 0 < B) (hz : 1 ≤ z) (hR : 0 < R)
    (hsize : 2*R*P.K ≤ P.c*(q:ℝ)^P.κ) (hcost : P.price*q < (c/8)^2*(g:ℝ)^2)
    (hband : ∀ i, (E i).Nonempty → u ≤ tubeA (d i) m)
    (hgap : ∀ i j : Fin N, (E i).Nonempty → (E j).Nonempty → 2 ≤ j.val-i.val →
      c/(8*u)*(↑(j.val-i.val:ℕ):ℝ) ≤ (d j:ℝ)-d i)
    (hloc : ∀ i (h : ℕ), P.T₀ ≤ m → 0 < h → h ≤ m →
      ∃ G bad : Set Environment, (∀ ω η, Set.EqOn ω η (pastTube (d i) m h R) →
        ω ∉ bad → η ∉ bad → ω ∈ E i → η ∈ G) ∧
        (LPP.iid LPP.uniformWeights).real G ≤ B*z*tubeW (d i) h/tubeW (d i) m ∧
        (LPP.iid LPP.uniformWeights).real bad + (LPP.iid LPP.uniformWeights).real bad ≤ err)
    (w : Fin (p+1) → Fin N) (hs : TubeSpaced g w) (he : ∀ i, (E (w i)).Nonempty) :
    TubeProxySelection E w (tubePrice P B c * z * q) err := by
  let x := fun i => (d (w i):ℝ)
  have hgap' (i : Fin p) : c/(8*u)*(tubeGap w i:ℝ) ≤ x i.succ-x i.castSucc :=
    hgap _ _ (he _) (he _) (hg.trans (hs i))
  have hmono : Monotone x := Fin.monotone_iff_le_succ.mpr fun i =>
    sub_nonneg.mp ((by positivity : 0 ≤ c/(8*u)*(tubeGap w i:ℝ)).trans (hgap' i))
  choose h hh hhm hq' hsep hprob using fun i : Fin p =>
    tube_choose P (e:=d (w i.castSucc)) hm hq hg (hs i) hc hu hB hz hcost (hband _ (he i.succ))
      (hgap' i)
  have hT (i : Fin p) : P.T₀ ≤ m := by
    have ht := (Nat.le_mul_of_pos_left _ hq).trans ((hq' i).trans (hhm i))
    omega
  choose G bad hgo hG hbad using fun i : Fin p =>
    hloc (w i.succ) (h i) (hT i) (hh i) (hhm i)
  let C := fun i : Fin p => pastTube (x i.succ) m (h i) R
  have hd (i j : Fin p) (hij : i < j) : Disjoint (C i) (C j) := by
    apply Disjoint.symm
    refine P.disjoint (tube_expand (d (w j.succ)).property) (tube_expand (d (w i.succ)).property)
      hR hq hsize (hq' j) (hhm j) (hhm i) ((hsep j).trans_le ?_)
    change (x j.succ-x j.castSucc)^2 * tubeW (x j.succ) (h j) ≤
      (x i.succ-x j.succ)^2 * tubeW (x j.succ) (h j)
    rw [← neg_sub (x j.succ) (x i.succ),neg_sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr (hmono Fin.castSucc_lt_succ.le))
        (sub_le_sub_left (hmono (show i.succ ≤ j.castSucc from hij)) _) _)
      (tubeW_pos _ _).le
  exact ⟨C,G,bad,bad,(fun i j hij =>
    (lt_or_gt_of_ne hij).elim (hd i j) (fun hji => (hd j i hji).symm)),
    hgo,fun j => (hG j).trans (hprob j),hbad⟩

#print axioms tube_choose
#print axioms tube_select
end KpzJumpAudit.FiniteLPP
