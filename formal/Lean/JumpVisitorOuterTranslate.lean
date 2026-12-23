import JumpVisitorTraceCount
import JumpActualWindowTranslate

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem visitorOuter_translate {ι : Type*} [Countable ι] {Bm : ℝ} (slope : ι → ℝ)
    (f : ∀ j, UniformTilt Bm (slope j)) (T a b i k : ℕ) (v W : ℝ)
    (hv : 0 ≤ v ∧ v ≤ 1) (hk : 0 < k) :
    (LPP.iid LPP.uniformWeights).real {ω | k ≤ visitorOuter slope f T a b v 0 W ω} ≤
    (LPP.iid LPP.uniformWeights).real {ω | k ≤ visitorOuter slope f T a b v i (i+W) ω} := by
  let μ := LPP.iid LPP.uniformWeights
  let g := LPP.translate (-(LPP.site (-(i:ℤ)) 0))
  let E := {ω | k ≤ visitorOuter slope f T a b v i (i+W) ω}
  have hp := LPP.iid_translate LPP.uniformWeights (-(LPP.site (-(i:ℤ)) 0))
  have htr : ∀ᵐ ω ∂μ, ∀ j n s x,
      backTrace (fun z=>(f j).profile z (g ω)) n s x + (-(i:ℤ)) =
      backTrace (fun z=>(f j).profile z ω) n (s+0) (x + (-(i:ℤ))) := by
    rw [ae_all_iff]
    intro j
    exact actual_trace_shift (uniform_contact_interior (slope j)) (f j).buse (-(i:ℤ)) 0
  let sh : (ℕ → ℤ) → (ℕ → ℤ) := fun p t => p t + i
  have hinj : Function.Injective sh := by
    intro p q he
    funext t
    exact add_right_cancel (congrFun he t : p t + (i:ℤ) = q t + i)
  have hsub : {ω | k ≤ visitorOuter slope f T a b v 0 W ω} ≤ᵐ[μ] g ⁻¹' E := by
    filter_upwards [htr] with ω ht hω
    obtain ⟨S,_,hcard,he,hd⟩ := (packingMax_threshold (visitorCandidates T 0 W)
      (visitorEvent slope f T v 0 W) (fun p q => slabDisjoint p q a b) ω k hk).mp hω
    change k ≤ visitorOuter slope f T a b v i (i+W) (g ω)
    apply hcard.trans
    rw [← Finset.card_image_of_injective S hinj]
    apply active_packing_bound
    · intro p hp'
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨⟨t,h₁,h₂,h₃⟩,j,hj⟩ := he q hq
      have hV : traceVisits T v i (i+W) (sh q) := by
        refine ⟨t,h₁,?_⟩
        dsimp only [sh]
        push_cast
        constructor <;> linarith
      have hF : sh q = forwardTrace (fun z => (f j).profile z (g ω)) T (sh q T) := by
        funext u
        have H := ht j (T-u) T (q T + i)
        rw [add_zero,add_neg_cancel_right] at H
        change q u + i = backTrace _ (T-u) T (q T + i)
        rw [congrFun hj u]
        unfold forwardTrace
        omega
      refine Finset.mem_filter.mpr ⟨?_,hV,j,hF⟩
      rw [hF] at hV ⊢
      exact forwardTrace_mem_candidates T _ _ _ hv _ _ hV
    · intro p hp' q hq' hne t h₁ h₂ h₃
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq'
      exact hd z hz w hw (fun h => hne (congrArg sh h)) t h₁ h₂
        (add_right_cancel (h₃ : z t + (i:ℤ) = w t + i))
  have hm : MeasurableSet E := measurableSet_le measurable_const
    (visitorOuter_measurable slope f T a b v i (i+W))
  have hh := measure_mono_ae hsub
  rw [hp.measure_preimage hm.nullMeasurableSet] at hh
  exact ENNReal.toReal_mono (measure_ne_top μ E) hh

#print axioms visitorOuter_translate
end KpzJumpAudit.FiniteLPP
