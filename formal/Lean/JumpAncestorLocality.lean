import JumpAncestorIntegerPadding

noncomputable section
namespace KpzJumpAudit

theorem layerParent_cone (Z Z' : ℕ→ℝ) (ω ω' : ℕ→ℕ→ℝ) (b d : ℝ)
    (t x : ℕ) (hZ : ∀ y,x-(t+1)≤y→y≤x→Z y=Z' y)
    (hω : ∀ u y,u≤t+1→x-(t+1-u)≤y→y≤x→ω u y=ω' u y) :
    layerParent Z ω b d t x=layerParent Z' ω' b d t x := by
  have h1 := layerValue_cone Z Z' ω ω' b d t x (fun y hy hxy=>hZ y (by omega) hxy)
    (fun u y hu hy hxy=>hω u y (by omega) (by omega) hxy)
  have h2 := layerValue_cone Z Z' ω ω' b d t (x-1) (fun y hy hxy=>hZ y (by omega) (by omega))
    (fun u y hu hy hxy=>hω u y (by omega) (by omega) (by omega))
  unfold layerParent
  rw [h1,h2]

theorem chainAncestor_cone (Z Z' : ℕ→ℝ) (ω ω' : ℕ→ℕ→ℝ) (b d : ℝ) :
    ∀ t x : ℕ, (∀ y,x-t≤y→y≤x→Z y=Z' y) →
      (∀ u y,u≤t→x-(t-u)≤y→y≤x→ω u y=ω' u y) →
      chainAncestor (layerParent Z ω b d) t x=chainAncestor (layerParent Z' ω' b d) t x := by
  intro t
  induction t with
  | zero => intro x hZ hω;rfl
  | succ t ih =>
    intro x hZ hω
    rw [chainAncestor,chainAncestor,←layerParent_cone Z Z' ω ω' b d t x hZ hω]
    let y := layerParent Z ω b d t x
    have h : y≤x ∧ x≤y+1 := layerParent_step Z ω b d t x
    exact ih y (fun z hz hzy=>hZ z (by omega) (by omega))
      (fun u z hu hz hzy=>hω u z (by omega) (by omega) (by omega))

#print axioms chainAncestor_cone
end KpzJumpAudit
