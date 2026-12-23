import JumpFarEndpoint

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def wideEnv (n : ℕ) (k : Fin (n+1)) (x : Site (n+n) → ℝᵒᵈ) (v : Site n) : ℝᵒᵈ :=
  x (translateSite (n+n) 0 k.val n (by omega) (by omega) v)

def wideEndpoint (n : ℕ) (k e : Fin (n+1)) (x : Site (n+n) → ℝᵒᵈ) (b d : ℝ) : ℝ :=
  endpointScore (⟨e.val-k.val,lt_of_le_of_lt (Nat.sub_le ..) e.isLt⟩ : Fin (n+1))
    (wideEnv n k x) b d

theorem wideEnv_law (n : ℕ) (k : Fin (n+1)) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] :
    MeasurePreserving (wideEnv n k)
      (Measure.infinitePi (fun _ : Site (n+n) => μ)) (Measure.infinitePi (fun _ : Site n => μ)) :=
  translated_law μ (n+n) 0 k.val n (by omega) (by omega)

theorem adjacent_wide_monge (n k : ℕ) (hk : k < n) (e f : Fin (n+1))
    (hf : k+1 ≤ f.val) (hfe : f.val ≤ e.val) (x : Site (n+n) → ℝᵒᵈ) (b d : ℝ) :
    wideEndpoint n ⟨k,by omega⟩ e x b d + wideEndpoint n ⟨k+1,by omega⟩ f x b d ≤ wideEndpoint n ⟨k,by omega⟩ f x b d + wideEndpoint n ⟨k+1,by omega⟩ e x b d := by
  let y : Fin (n+1) := ⟨e.val-k,by omega⟩
  let z : Fin (n+1) := ⟨f.val-(k+1),by omega⟩
  let X (v : Site (n+1)) := x (translateSite (n+n) 0 k (n+1) (by omega) (by omega) v)
  have hcross : z.val+1 ≤ y.val := by dsimp [y,z];omega
  have hm := endpoint_monge_general y z hcross X b d
  have henv0 : shiftEnv n 0 (by omega) X = wideEnv n (⟨k,by omega⟩ : Fin (n+1)) x := by
    funext v
    change x (translateSite (n+n) 0 k (n+1) _ _ (translateSite (n+1) 0 0 n _ _ v)) = _
    change _ = x (translateSite (n+n) 0 k n _ _ v)
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite]
  have henv1 : shiftEnv n 1 (by omega) X = wideEnv n (⟨k+1,by omega⟩ : Fin (n+1)) x := by
    funext v
    change x (translateSite (n+n) 0 k (n+1) _ _ (translateSite (n+1) 0 1 n _ _ v)) = _
    change _ = x (translateSite (n+n) 0 (k+1) n _ _ v)
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite] <;> omega
  rw [henv0,henv1] at hm
  have hz : (⟨z.val+1,by omega⟩ : Fin (n+1)) = ⟨f.val-k,by omega⟩ := Fin.ext (by dsimp [z];omega)
  have hy : (⟨y.val-1,by omega⟩ : Fin (n+1)) = ⟨e.val-(k+1),by omega⟩ := Fin.ext (by dsimp [y];omega)
  rw [hz,hy] at hm
  exact hm

/-- Monge for starts separated by arbitrary a. Telescope the adjacent
common-environment inequalities, never asserting independent paths. -/
theorem wide_monge (n : ℕ) (a e f : Fin (n+1)) (ha : a.val ≤ f.val) (hfe : f.val ≤ e.val)
    (x : Site (n+n) → ℝᵒᵈ) (b d : ℝ) :
    wideEndpoint n 0 e x b d + wideEndpoint n a f x b d ≤ wideEndpoint n 0 f x b d + wideEndpoint n a e x b d := by
  have hchain (k : ℕ) (hk : k ≤ a.val) :
      wideEndpoint n 0 e x b d - wideEndpoint n 0 f x b d ≤ wideEndpoint n (⟨k,by omega⟩ : Fin (n+1)) e x b d -
      wideEndpoint n (⟨k,by omega⟩ : Fin (n+1)) f x b d := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      have hs := adjacent_wide_monge n k (by omega) e f (by omega) hfe x b d
      linarith only [hprev,hs]
  have hh := hchain a.val le_rfl
  linarith only [hh]

#print axioms adjacent_wide_monge
#print axioms wide_monge
end KpzJumpAudit.FiniteLPP
