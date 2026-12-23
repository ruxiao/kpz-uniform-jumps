import JumpRightLimitMass
import JumpUniformJumpProfile
import JumpUniformJumpPower

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily) {a b : ℝ}

/-- Every jump has strictly positive height, and the full change on a
half-open interval is the finite sum of its jumps. Both the slopes and
the interval may depend on the environment. -/
theorem JRight_pure_jump :
    ∀ᵐ ω ∂iid uniformWeights, ∀ (x : LPP.Site) (a b : ℝ), a ≤ b →
      (∀ d ∈ jumpPoints (F.JRight x ω) a b, 0 < jumpHeight (F.JRight x ω) d) ∧
      (∑ᶠ d ∈ Ioc a b, jumpHeight (F.JRight x ω) d) = F.JRight x ω b - F.JRight x ω a := by
  filter_upwards [F.JRight_step] with ω hs x a b hab
  exact ⟨fun d hd => sub_pos.mpr
    ((mono_jump_iff (F.JRight_mono x ω) (F.JRight_rightLim x ω) d).mp hd.2),
    (hs x).sum_heights hab⟩

/-- The expected total jump height equals the slope length exactly. -/
theorem JRight_jump_mass (x : LPP.Site) (hab : a ≤ b) :
    Integrable (fun ω => ∑ᶠ d ∈ Ioc a b, jumpHeight (F.JRight x ω) d) (iid uniformWeights) ∧
    (∫ ω, ∑ᶠ d ∈ Ioc a b, jumpHeight (F.JRight x ω) d ∂iid uniformWeights) = b - a := by
  have he : (fun ω => ∑ᶠ d ∈ Ioc a b, jumpHeight (F.JRight x ω) d) =ᵐ[iid uniformWeights]
      (fun ω => F.JRight x ω b - F.JRight x ω a) :=
    F.JRight_pure_jump.mono fun _ h => (h x a b hab).2
  obtain ⟨hi, hi'⟩ := F.JRight_mean x a
  obtain ⟨hj, hj'⟩ := F.JRight_mean x b
  refine ⟨(hj.sub hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hj hi, hi', hj']

/-- Distinct heights and the count of jumps differ by exactly one for
each fixed compact interval. -/
theorem JRight_range_card (hab : a ≤ b) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ x : LPP.Site,
      (F.JRight x ω '' Icc a b).ncard = jumpCount (F.JRight x ω) a b + 1 := by
  refine ae_all_iff.mpr fun x => ?_
  filter_upwards [F.JRight_step, F.JRight_continuousAt x a] with ω hs ha
  exact (hs x).ncard_image_eq_count (F.JRight_mono x ω) hab ha

theorem JRight_range_moment (x : LPP.Site) (hab : a ≤ b) (q : ℝ) (hq : 1 ≤ q) (hq₂ : q < 2) :
    Integrable (fun ω => (((F.JRight x ω '' Icc a b).ncard - 1 : ℕ) : ℝ)^q)
      (iid uniformWeights) := by
  refine (F.JRight_jump_moment hab q hq hq₂ x).congr ?_
  filter_upwards [F.JRight_range_card hab] with ω h
  rw [h, Nat.add_sub_cancel]

/-- Exact probability of seeing at least one jump in [a,b], expressed by
the fixed pair's birth survival events in the same environment. -/
theorem JRight_jump_probability (x : LPP.Site) (hab : a ≤ b) :
    (iid uniformWeights).real {ω | 0 < jumpCount (F.JRight x ω) a b} =
      ∑' k, (iid uniformWeights).real (actualBirthSurvival (F.B a) (F.B b) k) := by
  rw [← F.J_separation hab (F.measurable a) (F.measurable b) (F.limit a) (F.limit b) x]
  apply measureReal_congr
  filter_upwards [F.JRight_step, F.JRight_eq x a, F.JRight_eq x b, F.JRight_continuousAt x a]
    with ω hs ha hb hc
  rw [← ha, ← hb, (hs x).jumpCount_eq, Set.ncard_pos ((hs x).jumps _ _)]
  constructor
  · rintro ⟨d, hd, hn⟩
    have had : a < d := hd.1.lt_of_ne fun h => hn (h ▸ hc)
    have hj := (mono_jump_iff (F.JRight_mono x ω) (F.JRight_rightLim x ω) d).mp hn
    exact (((F.JRight_mono x ω).le_leftLim had).trans_lt hj).trans_le
      (F.JRight_mono x ω hd.2) |>.ne
  · intro he
    obtain ⟨d, hd, hn⟩ := (hs x).exists_jump hab he
    exact ⟨d, Set.Ioc_subset_Icc_self hd, hn⟩

#print axioms JRight_jump_mass
#print axioms JRight_range_moment
#print axioms JRight_jump_probability
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
