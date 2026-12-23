import JumpMarkedGridLimit
import JumpUniformJump
import JumpGridClosureMeasurable

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ}

/-- Endpoints together with all rational slopes in the interval. -/
def markedTestSlopes (a b : ℝ) : Set (Icc a b) :=
  {d | (d:ℝ) = a ∨ (d:ℝ) = b ∨ (d:ℝ) ∈ Set.range (fun q : ℚ => (q:ℝ))}

theorem markedTestSlopes_countable (a b : ℝ) : (markedTestSlopes a b).Countable :=
  (((countable_range (fun q : ℚ => (q:ℝ))).insert b).insert a).preimage
    Subtype.val_injective

/-- Sort nested finite pieces of any countable mesh containing the
test slopes. Each finite piece is exactly the sampled set of a stage. -/
theorem marked_dense_grid (hab : a ≤ b) {S : Set (Icc a b)} (hS : S.Countable)
    (hcover : markedTestSlopes a b ⊆ S) :
    ∃ (G : DenseJumpGrid a b) (s : ℕ → Finset (Icc a b)), Monotone s ∧
      markedGridSlopes s = S ∧
      ∀ n, (Finset.range (G.len n+1)).image (G.z n) = s n := by
  have hne : S.Nonempty := ⟨⟨a, le_rfl, hab⟩, hcover (Or.inl rfl)⟩
  obtain ⟨w, hw⟩ := hS.exists_eq_range hne
  let s := fun n => (Finset.range (n+1)).image w
  have hn (n : ℕ) : (s n).Nonempty :=
    Finset.Nonempty.image (f := w) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  choose z hm he using fun n => markedGrid_sorted (s n) (hn n)
  have he' (n : ℕ) : (Finset.range ((s n).card+1)).image (z n) = s n := by
    ext i
    simpa only [Finset.mem_image] using (Finset.ext_iff.mp (he n) i)
  have hs : Monotone s := fun _ _ h =>
    Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ h))
  have hsl : markedGridSlopes s = S := by
    rw [hw]
    ext d
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact mem_iUnion.mpr ⟨j, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩
  refine ⟨⟨fun n => (s n).card, z, hm, ?_⟩, s, hs, hsl, he'⟩
  intro d hd htest
  have hmem : (⟨d, hd⟩ : Icc a b) ∈ markedGridSlopes s := hsl.symm ▸ hcover htest
  obtain ⟨n, hdn⟩ := mem_iUnion.mp hmem
  filter_upwards [eventually_ge_atTop n] with m hnm
  have hdm : (⟨d, hd⟩ : Icc a b) ∈ (Finset.range ((s m).card+1)).image (z m) := by
    rw [he']
    exact hs hnm hdn
  obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp hdm
  exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), congrArg Subtype.val hi'⟩

variable (F : UniformBusemannFamily) (x : LPP.Site)

theorem markedGridChanges_eventually (G : DenseJumpGrid a b) (s : ℕ → Finset (Icc a b))
    (he : ∀ n, (Finset.range (G.len n+1)).image (G.z n) = s n) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ᶠ n in atTop,
      markedGridChanges F x (s n) ω = (jumpCount (F.JRight x ω) a b : ℝ≥0∞) := by
  have heq : ∀ᵐ ω ∂iid uniformWeights, ∀ n j : ℕ,
      F.JRight x ω (G.z n j) = F.J x (G.z n j) ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => F.JRight_eq x (G.z n j)
  filter_upwards [F.JRight_step, F.JRight_continuousAt x a, heq] with ω hstep hcont heq'
  filter_upwards [(hstep x).eventually_gridChanges_closed hcont G] with n hn
  have hm : Monotone (fun j => F.JRight x ω (G.z n j)) :=
    fun _ _ h => F.JRight_mono x ω (G.mono n h)
  have hi : (s n).image (fun d : Icc a b => F.J x d ω) =
      (Finset.range (G.len n+1)).image (fun j => F.JRight x ω (G.z n j)) := by
    rw [← he n, Finset.image_image]
    exact Finset.image_congr fun j _ => (heq' n j).symm
  rw [markedGridChanges, hi, grid_change_count _ hm, Nat.add_sub_cancel,
    (hstep x).jumpCount_eq, ← hn]
  rfl

theorem markedGridChanges_limit_eq (G : DenseJumpGrid a b) (s : ℕ → Finset (Icc a b))
    (hs : Monotone s) (he : ∀ n, (Finset.range (G.len n+1)).image (G.z n) = s n) :
    (fun ω => (markedGridChangeLimit F x s ω).toReal) =ᵐ[iid uniformWeights]
      (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)) := by
  filter_upwards [markedGridChanges_eventually F x G s he] with ω hω
  have hm : Monotone (fun n => markedGridChanges F x (s n) ω) :=
    fun _ _ h => markedGridChanges_mono F x (hs h) ω
  have heq : markedGridChangeLimit F x s ω = (jumpCount (F.JRight x ω) a b : ℝ≥0∞) :=
    tendsto_nhds_unique (tendsto_atTop_iSup hm)
      (tendsto_const_nhds.congr' (hω.mono fun _ h => h.symm))
  exact (congrArg ENNReal.toReal heq).trans (ENNReal.toReal_natCast _)

variable (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- The jump intensity on a closed interval is the sum of the limiting
origin-survival probabilities. This holds for every countable mesh
containing both endpoints and all the rational slopes in the interval. -/
theorem marked_jumpCount_intensity (hab : a ≤ b) (hBm : 0 < Bm)
    {S : Set (Icc a b)} (hS : S.Countable) (hcover : markedTestSlopes a b ⊆ S) :
    Integrable (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)) (iid uniformWeights) ∧
    (∫ ω, (jumpCount (F.JRight x ω) a b : ℝ) ∂iid uniformWeights) =
      ∑' k, (iid uniformWeights).real (markedSurvival f S k) := by
  obtain ⟨G, s, hs, rfl, he⟩ := marked_dense_grid hab hS hcover
  have h := markedGridChanges_limit_eq F x G s hs he
  obtain ⟨_, hi, hI⟩ := markedGridChangeLimit_integrable f F x hab hBm s hs
  exact ⟨hi.congr h, (integral_congr_ae h.symm).trans hI⟩

/-- The same identity for the actual cardinality of the discontinuity
set, independently of the version of the count on exceptional paths. -/
theorem marked_jumpPoints_intensity (hab : a ≤ b) (hBm : 0 < Bm)
    {S : Set (Icc a b)} (hS : S.Countable) (hcover : markedTestSlopes a b ⊆ S) :
    Integrable (fun ω => ((jumpPoints (F.JRight x ω) a b).ncard : ℝ)) (iid uniformWeights) ∧
    (∫ ω, ((jumpPoints (F.JRight x ω) a b).ncard : ℝ) ∂iid uniformWeights) =
      ∑' k, (iid uniformWeights).real (markedSurvival f S k) := by
  have h : (fun ω => (jumpCount (F.JRight x ω) a b : ℝ)) =ᵐ[iid uniformWeights]
      (fun ω => ((jumpPoints (F.JRight x ω) a b).ncard : ℝ)) :=
    F.JRight_step.mono fun _ h => congrArg Nat.cast ((h x).jumpCount_eq a b)
  obtain ⟨hi, hI⟩ := marked_jumpCount_intensity F x f hab hBm hS hcover
  exact ⟨hi.congr h, (integral_congr_ae h.symm).trans hI⟩

/-- Unconditional compact-interval statement with one set of survival
probabilities for all sites and all versions of the family. -/
theorem marked_grid_intensity (a b : ℝ) (hab : a ≤ b) :
    ∃ (Bm C : ℝ) (f : ∀ d : Icc a b, UniformTilt Bm d), 0 < Bm ∧ 0 < C ∧
      (∀ k, MeasurableSet (markedSurvival f (markedTestSlopes a b) k)) ∧
      (∀ k, (iid uniformWeights).real (markedSurvival f (markedTestSlopes a b) k) ≤
        C * ((k:ℝ)+1)^(-(5:ℝ)/4)) ∧
      (Summable fun k => (iid uniformWeights).real (markedSurvival f (markedTestSlopes a b) k)) ∧
      ∀ (F : UniformBusemannFamily) (x : LPP.Site),
        Integrable (fun ω => ((jumpPoints (F.JRight x ω) a b).ncard : ℝ)) (iid uniformWeights) ∧
        (∫ ω, ((jumpPoints (F.JRight x ω) a b).ncard : ℝ) ∂iid uniformWeights) =
          ∑' k, (iid uniformWeights).real (markedSurvival f (markedTestSlopes a b) k) := by
  obtain ⟨B, hB, H⟩ := uniform_stationary_profile_compact a b hab
  have h (j : Icc a b) : Nonempty (UniformTilt B j) := by
    obtain ⟨ν, A, hν, hlim, hrep, hb, hm, _, _⟩ := H j j.property
    exact ⟨⟨ν, A, hν, hlim, hrep, hb, hm⟩⟩
  let g : ∀ j : Icc a b, UniformTilt B j := fun j => Classical.choice (h j)
  obtain ⟨C, hC, hpow⟩ := markedSurvival_countable_power g hab hB
  have hc := markedTestSlopes_countable a b
  exact ⟨B, C, g, hB, hC, markedSurvival_measurable g hc, hpow _ hc,
    markedSurvival_summable g hab hB hc,
    fun F x => marked_jumpPoints_intensity F x g hab hB hc Subset.rfl⟩

#print axioms marked_dense_grid
#print axioms markedGridChanges_limit_eq
#print axioms marked_jumpCount_intensity
#print axioms marked_jumpPoints_intensity
#print axioms marked_grid_intensity
end KpzJumpAudit.FiniteLPP
