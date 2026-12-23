import JumpPieceDiameter
import Mathlib.Data.List.Sublists

noncomputable section
open MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

def cellIndex (R x : ℝ) : ℤ := ⌊x/R⌋

theorem cellIndex_step (R x y : ℝ) (hR : 1≤R) (hxy : |y-x|≤R+1) :
    ∃ δ : Fin 5, cellIndex R y=cellIndex R x+(δ.val:ℤ)-2 := by
  have hpos : 0<R := by linarith
  have h1 : (y-x)/R≤2 := by
    apply (div_le_iff₀ hpos).mpr
    linarith only [(abs_le.mp hxy).2,hR]
  have h2 : -2≤(y-x)/R := by
    apply (le_div_iff₀ hpos).mpr
    linarith only [(abs_le.mp hxy).1,hR]
  have hdiff : y/R-x/R=(y-x)/R := by ring
  have hxf := Int.floor_le (x/R)
  have hxl := Int.lt_floor_add_one (x/R)
  have hyf := Int.floor_le (y/R)
  have hyl := Int.lt_floor_add_one (y/R)
  have hh1 : cellIndex R y-cellIndex R x≤2 := by
    have h : ((cellIndex R y-cellIndex R x:ℤ):ℝ)<3 := by
      push_cast
      unfold cellIndex
      linarith only [h1,hdiff,hxf,hxl,hyf,hyl]
    have hi : cellIndex R y-cellIndex R x<3 := by exact_mod_cast h
    omega
  have hh2 : -2≤cellIndex R y-cellIndex R x := by
    have h : (-3:ℝ)<((cellIndex R y-cellIndex R x:ℤ):ℝ) := by
      push_cast
      unfold cellIndex
      linarith only [h2,hdiff,hxf,hxl,hyf,hyl]
    have hi : (-3:ℤ)<cellIndex R y-cellIndex R x := by exact_mod_cast h
    omega
  let k := cellIndex R y-cellIndex R x+2
  have hk : 0≤k := by dsimp [k];omega
  have hk' : k≤4 := by dsimp [k];omega
  refine ⟨⟨k.toNat,by omega⟩,?_⟩
  have he := Int.toNat_of_nonneg hk
  change cellIndex R y=cellIndex R x+(k.toNat:ℤ)-2
  rw [he]
  unfold k
  omega

def stepCell (s : ℤ) (a : Fin 5) : ℤ := s+(a.val:ℤ)-2

def cellWalks : ℕ → ℤ → Finset (List ℤ)
| 0,_ => {[]}
| l+1,s => Finset.univ.biUnion fun a : Fin 5 => (cellWalks l (stepCell s a)).image (List.cons s)

theorem cellWalks_card (l : ℕ) (s : ℤ) : (cellWalks l s).card≤5^l := by
  induction l generalizing s with
  | zero => simp [cellWalks]
  | succ l ih =>
    unfold cellWalks
    have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 5))
      (fun a => (cellWalks l (stepCell s a)).image (List.cons s)) (5^l)
      (fun a _ => Finset.card_image_le.trans (ih _))
    simpa [pow_succ,mul_comm] using h

theorem cellWalks_length {l : ℕ} {s : ℤ} {L : List ℤ} (h : L∈cellWalks l s) : L.length=l := by
  induction l generalizing s L with
  | zero => simpa [cellWalks] using h
  | succ l ih =>
    rw [cellWalks] at h
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨L',hL',rfl⟩ := Finset.mem_image.mp ha
    simp [ih hL']

theorem PieceChain.cellWalks_mem {S X : ℕ → ℝ} {H R : ℝ} {n i r : ℕ} {L : List (ℕ×ℕ)}
    (hH : 0<H) (hR : 1≤R) (h : PieceChain S X H R n i L r)
    (hstep : ∀ k, i≤k → k<n → S (k+1)-S k≤H)
    (hmove : ∀ k, i≤k → k<n → |X (k+1)-X k|≤1) :
    L.map (fun a => cellIndex R (X a.1))∈cellWalks L.length (cellIndex R (X i)) := by
  induction h with
  | nil i h => simp [cellWalks]
  | cons i j L r hcomp hj hchain ih =>
    have hi := hcomp.1.le
    have hrad := (CompletePiece.upper hH (by linarith : 0<R) hcomp
      (fun k hk hkj => hstep k hk (hkj.trans_le hj)) (fun k hk hkj => hmove k hk (hkj.trans_le hj))).2 j hi le_rfl
    obtain ⟨a,ha⟩ := cellIndex_step R (X i) (X j) hR hrad
    have hmem := ih (fun k hk hkn => hstep k (hi.trans hk) hkn) (fun k hk hkn => hmove k (hi.trans hk) hkn)
    simp only [List.map_cons,List.length_cons,cellWalks]
    apply Finset.mem_biUnion.mpr
    refine ⟨a,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,?_,rfl⟩⟩
    rwa [← show cellIndex R (X j)=stepCell (cellIndex R (X i)) a from ha]

def allWalks (l : ℕ) (base : ℤ) : Finset (List ℤ) := cellWalks l base ∪ cellWalks l (base+1)

theorem allWalks_card (l : ℕ) (base : ℤ) : (allWalks l base).card≤2*5^l := by
  unfold allWalks
  exact (Finset.card_union_le _ _).trans ((add_le_add (cellWalks_card l base) (cellWalks_card l (base+1))).trans_eq (by ring))

def selectedLists (l : ℕ) (base : ℤ) : Finset (List ℤ) :=
  (allWalks l base).biUnion fun L => L.sublists.toFinset.filter fun K => l≤4*K.length

theorem selectedLists_card (l : ℕ) (base : ℤ) :
    (selectedLists l base).card≤2*10^l := by
  unfold selectedLists
  have h := Finset.card_biUnion_le_card_mul (allWalks l base)
    (fun L => L.sublists.toFinset.filter fun K => l≤4*K.length) (2^l) (fun L hL => by
      have hlen : L.length=l := by rcases Finset.mem_union.mp hL with h | h <;> exact cellWalks_length h
      exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le L.sublists).trans_eq (by rw [List.length_sublists,hlen])))
  calc
    _ ≤ (allWalks l base).card*2^l := h
    _ ≤ (2*5^l)*2^l := Nat.mul_le_mul_right _ (allWalks_card l base)
    _ = _ := by rw [mul_assoc,← mul_pow];norm_num

theorem selectedLists_mem {l : ℕ} {base : ℤ} {L K : List ℤ}
    (hL : L∈allWalks l base) (hK : K.Sublist L) (hk : l≤4*K.length) :
    K∈selectedLists l base := by
  apply Finset.mem_biUnion.mpr
  exact ⟨L,hL,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hK),hk⟩⟩

theorem selectedLists_large {l : ℕ} {base : ℤ} {K : List ℤ}
    (hK : K∈selectedLists l base) : l≤4*K.length := by
  obtain ⟨L,hL,h⟩ := Finset.mem_biUnion.mp hK
  exact (Finset.mem_filter.mp h).2

#print axioms PieceChain.cellWalks_mem
#print axioms selectedLists_card
end KpzJumpAudit.FiniteLPP
