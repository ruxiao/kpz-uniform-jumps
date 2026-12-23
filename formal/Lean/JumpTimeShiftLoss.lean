import JumpMiddleWindow
import JumpSegJoin

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Shift a padded starting-window loss in time and space. The proof
uses an injective coordinate restriction, not independence between
windows or a new copy for each path. -/
theorem shift_start_window_loss (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (M N u m i W s y : ℕ) (ht : s+M≤N) (hx : y+M≤N)
    (hi : i+W+m≤M) (hu : u+m≤M) (b d H p : ℝ)
    (hp : p≤(Measure.infinitePi (fun _ : Site M => μ)).real
      (segEvent M (middleWindowPred u m i W false) b d H)ᶜ) :
    p≤(Measure.infinitePi (fun _ : Site N => μ)).real
      (segEvent N (middleWindowPred (s+u) m (y+i) W false) b d H)ᶜ := by
  let P := Measure.infinitePi (fun _ : Site N => μ)
  let Q := Measure.infinitePi (fun _ : Site M => μ)
  let f (ω : Site N → ℝᵒᵈ) (v : Site M) := ω (translateSite N s y M ht hx v)
  let E := (segEvent M (middleWindowPred u m i W false) b d H)ᶜ
  let F := (segEvent N (middleWindowPred (s+u) m (y+i) W false) b d H)ᶜ
  have hf : MeasurePreserving f P Q := translated_law μ N s y M ht hx
  have hmeas : MeasurableSet E := (segEvent_measurable _ _ _ _ _).compl
  have hsub : f ⁻¹' E ⊆ F := by
    intro ω hω hbad
    obtain ⟨a,ha,haS⟩ := hbad
    have htime := ha.1
    have hlen := ha.2.1
    have hstart : y+i≤Seg.startPos a ∧ Seg.startPos a<y+i+W := ha.2.2
    let c := Seg.make M u (Seg.startPos a-y) m (Seg.disp a) hu
      (by omega) (by have := Seg.dispBound a;omega)
    have hc : middleWindowPred u m i W false c := ⟨rfl,rfl,by
      change i≤Seg.startPos a-y ∧ Seg.startPos a-y < i+W
      omega⟩
    let a' := Seg.make N (s+u) (Seg.startPos a) m (Seg.disp a)
      (by have := Seg.timeBound a; omega)
      (by have := Seg.spaceBound a; omega) (by have := Seg.dispBound a; omega)
    have hae : a'=a := Seg.ext_coords htime.symm rfl hlen.symm rfl
    have hcs : Seg.score c (f ω) b d=Seg.score a' ω b d := by
      have he : Seg.env c (f ω)=Seg.env a' ω := by
        funext v
        change ω (translateSite N s y M ht hx (translateSite M u (Seg.startPos a-y) m _ _ v))=
          ω (translateSite N (s+u) (Seg.startPos a) m _ _ v)
        congr 1
        apply Prod.ext <;> apply Fin.ext <;> simp [translateSite] <;> omega
      unfold Seg.score
      rw [he]
      rfl
    rw [hae] at hcs
    exact hω ⟨c,hc,by simpa only [hcs] using haS⟩
  have hpre : P.real (f ⁻¹' E)=Q.real E := by
    unfold Measure.real
    rw [hf.measure_preimage hmeas.nullMeasurableSet]
  exact hp.trans (hpre.symm.le.trans (measureReal_mono (μ:=P) hsub))

#print axioms shift_start_window_loss
end KpzJumpAudit.FiniteLPP
