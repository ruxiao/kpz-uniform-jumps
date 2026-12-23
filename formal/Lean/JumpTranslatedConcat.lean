import JumpFreeConcat

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- The finite endpoint maximum reads exactly arrival layers 1,…,h. -/
theorem endpoint_read_arrivals {h : ℕ} (y : Fin (h+1)) (b d : ℝ)
    {x x' : Site h → ℝᵒᵈ} (heq : EqOn x x' {v | 0<layer v}) :
    endpointScore y x b d=endpointScore y x' b d := by
  have h (p : Path h y) : prefixScore x b d p h=prefixScore x' b d p h := by
    have hh := suffix_depends p b d 0 (by omega) heq
    simpa only [prefix_zero,sub_zero] using hh
  unfold endpointScore
  congr 1
  funext p
  exact h p

theorem translate_endpoint_read (N s x h : ℕ) (ht : s+h≤N) (hx : x+h≤N)
    (y : Fin (h+1)) (b d : ℝ) {ω ω' : Site N → ℝᵒᵈ}
    (heq : EqOn ω ω' {v | s<layer v ∧ layer v≤s+h}) :
    endpointScore y (fun v => ω (translateSite N s x h ht hx v)) b d =
      endpointScore y (fun v => ω' (translateSite N s x h ht hx v)) b d := by
  apply endpoint_read_arrivals y b d
  intro v hv
  apply heq
  change s<s+v.1.val ∧ s+v.1.val≤s+h
  change 0<v.1.val at hv
  omega

/-- Actual score concatenation at any translated start without assuming
the two path scores independent. The local paths are joined by the
already kernel-verified path splice inside the common environment. -/
theorem translated_concat_endpoint_ge (N s x m n : ℕ) (ht : s+m+n≤N) (hx : x+m+n≤N)
    (y : Fin (m+1)) (z : Fin (n+1)) (ω : Site N → ℝᵒᵈ) (b d : ℝ) :
    endpointScore y (fun v => ω (translateSite N s x m (by omega) (by omega) v)) b d +
      endpointScore z (fun v => ω (translateSite N (s+m) (x+y.val) n (by omega) (by omega) v)) b d ≤
    endpointScore (⟨y.val+z.val,by omega⟩ : Fin (m+n+1))
      (fun v => ω (translateSite N s x (m+n) (by omega) (by omega) v)) b d := by
  let X (v : Site (m+n)) := ω (translateSite N s x (m+n) (by omega) (by omega) v)
  have H := concat_endpoint_ge m n y z X b d
  have hp : (fun v : Site m => X (translateSite (m+n) 0 0 m (by omega) (by omega) v)) =
      fun v => ω (translateSite N s x m (by omega) (by omega) v) := by
    funext v
    change ω (translateSite N s x (m+n) _ _ (translateSite (m+n) 0 0 m _ _ v)) =
      ω (translateSite N s x m _ _ v)
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite]
  have hq : (fun v : Site n => X (translateSite (m+n) m y.val n (by omega) (by omega) v)) =
      fun v => ω (translateSite N (s+m) (x+y.val) n (by omega) (by omega) v) := by
    funext v
    change ω (translateSite N s x (m+n) _ _ (translateSite (m+n) m y.val n _ _ v)) =
      ω (translateSite N (s+m) (x+y.val) n _ _ v)
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite,Nat.add_assoc]
  rw [hp,hq] at H
  exact H

#print axioms translate_endpoint_read
#print axioms translated_concat_endpoint_ge
end KpzJumpAudit.FiniteLPP
