import JumpFiniteLPP
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Deterministic arrival-site tube in antidiagonal time. -/
def tubeSites (n : ℕ) (v R : ℝ) : Finset (Site n) :=
  Finset.univ.filter (fun s => 0<s.1.val ∧ |(s.2.val:ℝ)-v*s.1.val|≤R)

theorem mem_tubeSites (n : ℕ) (v R : ℝ) (s : Site n) :
    s ∈ tubeSites n v R ↔ 0<s.1.val ∧ |(s.2.val:ℝ)-v*s.1.val|≤R := by
  classical
  simp [tubeSites]

theorem tubeSites_card (n : ℕ) (v R : ℝ) (hR : 0≤R) :
    ((tubeSites n v R).card:ℝ)≤n*(2*R+4) := by
  classical
  let C : ℤ := ⌈R⌉
  let J := Finset.Icc (-C) (C+1)
  let D := Finset.range n ×ˢ J
  let f (s : Site n) := (s.1.val-1,(s.2.val:ℤ)-⌊v*s.1.val⌋)
  have hC : 0≤C := Int.ceil_nonneg_of_neg_one_lt (by linarith)
  have hmap : ∀ s ∈ tubeSites n v R, f s∈D := by
    intro s hs
    obtain ⟨ht,hz⟩ := (mem_tubeSites n v R s).mp hs
    have ht' : s.1.val≤n := Nat.le_of_lt_succ s.1.isLt
    have hf0 := Int.floor_le (v*s.1.val)
    have hf1 := Int.lt_floor_add_one (v*s.1.val)
    have hceil := Int.le_ceil R
    rw [abs_le] at hz
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change s.1.val-1<n; omega),Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
    · change -C≤(s.2.val:ℤ)-⌊v*s.1.val⌋
      exact_mod_cast (show -(C:ℝ)≤(s.2.val:ℝ)-(⌊v*s.1.val⌋:ℤ) by linarith only [hz.1,hceil,hf0])
    · change (s.2.val:ℤ)-⌊v*s.1.val⌋≤C+1
      exact_mod_cast (show (s.2.val:ℝ)-(⌊v*s.1.val⌋:ℤ)≤(C:ℝ)+1 by linarith only [hz.2,hceil,hf1])
  have hinj : ∀ a ∈ tubeSites n v R, ∀ b ∈ tubeSites n v R,f a=f b→a=b := by
    intro a ha b hb he
    have ha' := ((mem_tubeSites n v R a).mp ha).1
    have hb' := ((mem_tubeSites n v R b).mp hb).1
    have h := congrArg Prod.fst he
    change a.1.val-1=b.1.val-1 at h
    have ht : a.1.val=b.1.val := by omega
    have hh := congrArg Prod.snd he
    change (a.2.val:ℤ)-⌊v*a.1.val⌋=(b.2.val:ℤ)-⌊v*b.1.val⌋ at hh
    rw [ht] at hh
    apply Prod.ext <;> apply Fin.ext
    · exact ht
    · omega
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  have hJ : (J.card:ℤ)=2*C+2 := by
    unfold J
    rw [Int.card_Icc_of_le (a := -C) (b := C+1) (by omega)]
    ring
  have hJ' : (J.card:ℝ)=2*(C:ℝ)+2 := by exact_mod_cast hJ
  have hD : (D.card:ℝ)=n*(2*(C:ℝ)+2) := by
    unfold D
    rw [Finset.card_product,Finset.card_range,Nat.cast_mul,hJ']
  have hceil := Int.ceil_lt_add_one R
  refine (show ((tubeSites n v R).card:ℝ)≤D.card by exact_mod_cast hcard).trans ?_
  rw [hD]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hceil]

#print axioms tubeSites_card
end KpzJumpAudit.FiniteLPP
