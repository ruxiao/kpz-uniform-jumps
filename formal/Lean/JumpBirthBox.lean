import Mathlib.Tactic

noncomputable section
open Classical
namespace KpzJumpAudit.FiniteLPP

def birthBoxSite (m : ℕ) (v L : ℝ) (p : ℕ × ℕ) : ℤ × ℤ :=
  let t : ℤ := m + (p.1:ℤ) + 1
  (t, ⌈L + v*t⌉ + (p.2:ℤ))

/-- Use a half-open moving window.  Its left endpoint need not be integral. -/
def birthBox (m W : ℕ) (v L : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.range m ×ˢ Finset.range W).image (birthBoxSite m v L)

theorem birthBox_card (m W : ℕ) (v L : ℝ) : (birthBox m W v L).card = m*W := by
  have hinj : Function.Injective (birthBoxSite m v L) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨ht,hx⟩ := Prod.mk.inj h
    change (m:ℤ) + a + 1 = (m:ℤ) + c + 1 at ht
    have he : a = c := by omega
    subst c
    dsimp only at hx
    exact Prod.ext rfl (by omega)
  unfold birthBox
  rw [Finset.card_image_of_injective _ hinj,Finset.card_product,Finset.card_range,Finset.card_range]

theorem birthBox_mem {m W : ℕ} {v L : ℝ} {z : ℤ × ℤ} (hz : z ∈ birthBox m W v L) :
    (m:ℤ) < z.1 ∧ z.1 ≤ 2*(m:ℤ) ∧
    L ≤ (z.2:ℝ) - v*z.1 ∧ (z.2:ℝ) - v*z.1 < L + W := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  have hma : a < m := Finset.mem_range.mp ha
  have hwb : b < W := Finset.mem_range.mp hb
  dsimp only [birthBoxSite]
  refine ⟨by omega,by omega,?_⟩
  let t := (m:ℤ) + a + 1
  change L ≤ ((⌈L + v*t⌉ + (b:ℤ) : ℤ):ℝ) - v*t ∧
    ((⌈L + v*t⌉ + (b:ℤ) : ℤ):ℝ) - v*t < L + W
  rw [Int.cast_add,Int.cast_natCast]
  have hb' : (b:ℝ)+1 ≤ (W:ℝ) := by exact_mod_cast (show b+1 ≤ W from hwb)
  constructor
  · linarith [Int.le_ceil (L + v*t), Nat.cast_nonneg (α := ℝ) b]
  · linarith [Int.ceil_lt_add_one (L + v*t)]

#print axioms birthBox_card
#print axioms birthBox_mem
end KpzJumpAudit.FiniteLPP

