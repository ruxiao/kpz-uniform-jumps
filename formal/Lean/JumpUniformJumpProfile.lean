import JumpUniformJumpCount

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- The discrete Burgers update for adjacent profile increments, with
the weights indexed as in the original landscape. -/
def ProfileRecursion (u : ℤ → ℤ → Environment → ℝ → ℝ) (ω : Environment) (d : ℝ) : Prop :=
  ∀ t x : ℤ, u t x ω d =
    ω (-(site (x+1) t)) - ω (-(site x t)) +
      max 0 (u (t-1) x ω d) + min 0 (u (t-1) (x-1) ω d)

private theorem difference_update (w h : Row) (x : ℤ) :
    update w h (x+1) - update w h x =
      w (x+1) - w x + max 0 (h (x+1)-h x) + min 0 (h x-h (x-1)) := by
  unfold update
  rw [add_sub_cancel_right]
  rcases le_total (h x) (h (x+1)) with h₁ | h₁ <;>
    rcases le_total (h x) (h (x-1)) with h₂ | h₂ <;>
    simp [max_def, min_def] <;> split_ifs <;> linarith

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

/-- Spatial increment with the forward indexing of LPP.Profile.J. -/
def profileRight (t x : ℤ) : Environment → ℝ → ℝ :=
  F.JRight (-(site (x+1) t))

theorem profileRight_measurable (t x : ℤ) :
    Measurable fun p : Environment × ℝ => F.profileRight t x p.1 p.2 :=
  F.JRight_measurable _

theorem profileRight_eq {d : ℝ} {B : BusemannField}
    (hB : BusemannLimit uniformWeights (uniformContact d) B) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ t x : ℤ, F.profileRight t x ω d =
      H t (actualTiltState B ω) (x+1) - H t (actualTiltState B ω) x := by
  have h : ∀ᵐ ω ∂iid uniformWeights, ∀ y, F.JRight y ω d = F.J y d ω :=
    ae_all_iff.mpr fun y => F.JRight_eq y d
  filter_upwards [h, (F.limit d).unique hB (uniform_contact_interior d),
    actualTiltState_J_eq (uniform_contact_interior d) hB] with ω he hω hj t x
  unfold profileRight
  rw [he, hj, J, hω]
  congr 1
  ext <;> simp [site]
  omega

theorem profileRight_update_fixed (d : ℝ) :
    ∀ᵐ ω ∂iid uniformWeights, ProfileRecursion F.profileRight ω d := by
  obtain ⟨_, _, ht⟩ := uniform_stationary_profile_compact d d le_rfl
  obtain ⟨_, B, hν, _, hr, hb, _⟩ := ht d ⟨le_rfl, le_rfl⟩
  filter_upwards [F.profileRight_eq hb, actualTiltState_update hν hr] with ω he hu t x
  rw [he, he, he, sub_add_cancel, hu t]
  exact difference_update _ _ x

theorem profileRight_step : ∀ᵐ ω ∂iid uniformWeights, ∀ t x : ℤ,
    LocalJumpStep (F.profileRight t x ω) :=
  F.JRight_step.mono fun _ h _ _ => h _

/-- On a common full event the continuum of right versions satisfies
the same update. Only the rational parameter identities are intersected. -/
theorem profileRight_update :
    ∀ᵐ ω ∂iid uniformWeights, ∀ d, ProfileRecursion F.profileRight ω d := by
  have h : ∀ᵐ ω ∂iid uniformWeights, ∀ q : ℚ, ProfileRecursion F.profileRight ω q :=
    ae_all_iff.mpr fun q => F.profileRight_update_fixed q
  filter_upwards [F.profileRight_step, h] with ω hs hq d t x
  have ht := ((hs t x).right d).and
    (((hs (t-1) x).right d).and ((hs (t-1) (x-1)).right d))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.filter_mono (nhdsWithin_mono d Set.Ioi_subset_Ici_self))
  obtain ⟨q, hdq, hqu⟩ := exists_rat_btwn (show d < u from hu)
  obtain ⟨h₁, h₂, h₃⟩ := hsub (show (q:ℝ) ∈ Ioo d u from ⟨hdq, hqu⟩)
  rw [← h₁, ← h₂, ← h₃]
  exact hq q t x

/-- Changing the representatives at each slope cannot change the
right process, even on random slopes outside the rationals. -/
theorem JRight_unique (G : UniformBusemannFamily) : ∀ᵐ ω ∂iid uniformWeights,
    ∀ x : LPP.Site, F.JRight x ω = G.JRight x ω := by
  have he : ∀ᵐ ω ∂iid uniformWeights, ∀ q : ℚ, F.B q ω = G.B q ω :=
    ae_all_iff.mpr fun q => (F.limit q).unique (G.limit q) (uniform_contact_interior q)
  filter_upwards [he] with ω h x
  have heq : (fun q : ℚ => F.J x q ω) = (fun q : ℚ => G.J x q ω) := by
    funext q
    rw [J, J, h]
  exact congrArg ratRight heq

theorem JRight_translate : ∀ᵐ ω ∂iid uniformWeights,
    ∀ x z : LPP.Site, F.JRight x (translate z ω) = F.JRight (x+z) ω := by
  have he : ∀ᵐ ω ∂iid uniformWeights, ∀ (q : ℚ) (z x y : LPP.Site),
      F.B q (translate z ω) x y = F.B q ω (x+z) (y+z) :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun z =>
      actual_busemann_translate (uniform_contact_interior q) (F.limit q) z
  filter_upwards [he] with ω h x z
  have heq : (fun q : ℚ => F.J x q (translate z ω)) = (fun q : ℚ => F.J (x+z) q ω) := by
    funext q
    rw [J, J, h, add_right_comm x]
  exact congrArg ratRight heq

end UniformBusemannFamily

/-- Unconditional profile-level local jump statement. A single jointly
measurable process represents every deterministic directional increment,
with the recursion and finite jump counts holding simultaneously. -/
theorem uniform_profile_local_jump :
    ∃ u : ℤ → ℤ → Environment → ℝ → ℝ,
      (∀ t x, Measurable fun p : Environment × ℝ => u t x p.1 p.2) ∧
      (∀ t x a b, Measurable fun ω => jumpCount (u t x ω) a b) ∧
      (∀ d B, BusemannLimit uniformWeights (uniformContact d) B →
        ∀ᵐ ω ∂iid uniformWeights, ∀ t x, u t x ω d =
          H t (actualTiltState B ω) (x+1) - H t (actualTiltState B ω) x) ∧
      (∀ d, ∀ᵐ ω ∂iid uniformWeights, ∀ t x, ContinuousAt (u t x ω) d) ∧
      ∀ᵐ ω ∂iid uniformWeights, (∀ d, ProfileRecursion u ω d) ∧
        ∀ t x, Monotone (u t x ω) ∧ LocalJumpStep (u t x ω) ∧
          ∀ a b, jumpCount (u t x ω) a b = (jumpPoints (u t x ω) a b).ncard := by
  obtain ⟨F⟩ := uniformBusemannFamily_nonempty
  refine ⟨F.profileRight, F.profileRight_measurable,
    fun _ _ => F.JRight_count_measurable _, fun _ _ hB => F.profileRight_eq hB,
    fun d => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => F.JRight_continuousAt _ d, ?_⟩
  filter_upwards [F.profileRight_update, F.profileRight_step] with ω hu hs
  exact ⟨hu, fun t x => ⟨F.JRight_mono _ _, hs t x, (hs t x).jumpCount_eq⟩⟩

#print axioms uniform_profile_local_jump
#print axioms UniformBusemannFamily.JRight_unique
#print axioms UniformBusemannFamily.JRight_translate
end KpzJumpAudit.FiniteLPP
