import JumpFarUnion

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Common environment for a box of height n and starts 0,…,m.
The actual square has side length m+n, not just n. -/
def slabEnv (n m : ℕ) (k : Fin (m+1)) (x : Site (n+m) → ℝᵒᵈ) (v : Site n) : ℝᵒᵈ :=
  x (translateSite (n+m) 0 k.val n (by omega) (by omega) v)

def slabEndpoint (n m : ℕ) (k : Fin (m+1)) (e : Fin (n+m+1))
    (x : Site (n+m) → ℝᵒᵈ) (b d : ℝ) : ℝ :=
  endpointScore (⟨min n (e.val-k.val),by omega⟩ : Fin (n+1)) (slabEnv n m k x) b d

theorem slabEnv_law (n m : ℕ) (k : Fin (m+1)) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] :
    MeasurePreserving (slabEnv n m k)
      (Measure.infinitePi (fun _ : Site (n+m) => μ)) (Measure.infinitePi (fun _ : Site n => μ)) :=
  translated_law μ (n+m) 0 k.val n (by omega) (by omega)

theorem slabEndpoint_measurable (n m : ℕ) (k : Fin (m+1)) (e : Fin (n+m+1)) (b d : ℝ) :
    Measurable (fun x => slabEndpoint n m k e x b d) :=
  (endpoint_score_measurable _ b d).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem slabEndpoint_antitone (n m : ℕ) (k : Fin (m+1)) (e : Fin (n+m+1)) (b d : ℝ) :
    Antitone (fun x => slabEndpoint n m k e x b d) := by
  intro x x' h
  exact endpointScore_antitone _ b d (fun v => h (translateSite (n+m) 0 k.val n (by omega) (by omega) v))

theorem slabEndpoint_eq (n m : ℕ) (k : Fin (m+1)) (e : Fin (n+m+1))
    (he : e.val ≤ k.val+n) (x : Site (n+m) → ℝᵒᵈ) (b d : ℝ) :
    slabEndpoint n m k e x b d = endpointScore ⟨e.val-k.val,by omega⟩ (slabEnv n m k x) b d := by
  unfold slabEndpoint
  congr 1
  apply Fin.ext
  simp only [Fin.val_mk,Nat.min_eq_right (show e.val-k.val≤n by omega)]

/-- Adjacent Monge in an arbitrary finite slab for feasible crossed sites. -/
theorem slab_adjacent_monge (n m k : ℕ) (hk : k < m) (e f : Fin (n+m+1))
    (hf : k+1 ≤ f.val) (hfe : f.val ≤ e.val) (he : e.val ≤ k+n)
    (x : Site (n+m) → ℝᵒᵈ) (b d : ℝ) :
    slabEndpoint n m ⟨k,by omega⟩ e x b d + slabEndpoint n m ⟨k+1,by omega⟩ f x b d ≤
    slabEndpoint n m ⟨k,by omega⟩ f x b d + slabEndpoint n m ⟨k+1,by omega⟩ e x b d := by
  let y : Fin (n+1) := ⟨e.val-k,by omega⟩
  let z : Fin (n+1) := ⟨f.val-(k+1),by omega⟩
  let X (v : Site (n+1)) := x (translateSite (n+m) 0 k (n+1) (by omega) (by omega) v)
  have hcross : z.val+1 ≤ y.val := by dsimp [y,z];omega
  have hm := endpoint_monge_general y z hcross X b d
  have henv0 : shiftEnv n 0 (by omega) X = slabEnv n m (⟨k,by omega⟩ : Fin (m+1)) x := by
    funext v
    change x (translateSite (n+m) 0 k (n+1) _ _ (translateSite (n+1) 0 0 n _ _ v)) = _
    change _ = x (translateSite (n+m) 0 k n _ _ v)
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite]
  have henv1 : shiftEnv n 1 (by omega) X = slabEnv n m (⟨k+1,by omega⟩ : Fin (m+1)) x := by
    funext v
    change x (translateSite (n+m) 0 k (n+1) _ _ (translateSite (n+1) 0 1 n _ _ v)) = _
    change _ = x (translateSite (n+m) 0 (k+1) n _ _ v)
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite] <;> omega
  rw [henv0,henv1] at hm
  have hz : (⟨z.val+1,by omega⟩ : Fin (n+1)) = ⟨f.val-k,by omega⟩ := Fin.ext (by dsimp [z];omega)
  have hy : (⟨y.val-1,by omega⟩ : Fin (n+1)) = ⟨e.val-(k+1),by omega⟩ := Fin.ext (by dsimp [y];omega)
  rw [hz,hy] at hm
  rw [slabEndpoint_eq n m _ e (by dsimp;omega),slabEndpoint_eq n m _ f (by dsimp;omega),
    slabEndpoint_eq n m _ f (by dsimp;omega),slabEndpoint_eq n m _ e (by dsimp;omega)]
  exact hm

/-- General two-start Monge on any width of common finite environment. -/
theorem slab_monge (n m : ℕ) (s a : Fin (m+1)) (e f : Fin (n+m+1))
    (hsa : s.val ≤ a.val) (ha : a.val ≤ f.val) (hfe : f.val ≤ e.val) (he : e.val ≤ s.val+n)
    (x : Site (n+m) → ℝᵒᵈ) (b d : ℝ) :
    slabEndpoint n m s e x b d + slabEndpoint n m a f x b d ≤
      slabEndpoint n m s f x b d + slabEndpoint n m a e x b d := by
  have hchain (l : ℕ) (hl : s.val+l ≤ a.val) :
      slabEndpoint n m s e x b d - slabEndpoint n m s f x b d ≤
      slabEndpoint n m (⟨s.val+l,by omega⟩ : Fin (m+1)) e x b d -
      slabEndpoint n m (⟨s.val+l,by omega⟩ : Fin (m+1)) f x b d := by
    induction l with
    | zero =>
      have hs : (⟨s.val+0,by omega⟩ : Fin (m+1)) = s := Fin.ext (by simp)
      simp only [hs]
      exact le_rfl
    | succ l ih =>
      have hp := ih (by omega)
      have hs := slab_adjacent_monge n m (s.val+l) (by omega) e f (by omega) hfe (by omega) x b d
      have hfin : (⟨s.val+(l+1),by omega⟩ : Fin (m+1)) = ⟨s.val+l+1,by omega⟩ := Fin.ext (by change s.val+(l+1)=s.val+l+1;omega)
      rw [hfin]
      linarith only [hp,hs]
  have hh := hchain (a.val-s.val) (by omega)
  have hfin : (⟨s.val+(a.val-s.val),by omega⟩ : Fin (m+1)) = a := Fin.ext (by change s.val+(a.val-s.val)=a.val;omega)
  rw [hfin] at hh
  linarith only [hh]

#print axioms slab_monge
end KpzJumpAudit.FiniteLPP
