import JumpStripCoverGood
import JumpMiddleWindow

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Combine the simultaneous geometric upper bounds with the fixed
number of path-loss windows. Upper events associated on the dual order
are decreasing in actual weights, including the diameter penalty. -/
theorem strip_family_and_losses {N T : ℕ} (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (b d K κ z x0 : ℝ) (W L k : ℕ) (P : Fin k→Segment N→Prop)
    (H p q : ℝ) (hp : 0≤p) (hq : 0≤q)
    (hgood : p≤(Measure.infinitePi (fun _ : Site N=>μ)).real
      (goodStripFamily N T μ b d K κ z x0 W L))
    (hloss : ∀ j : Fin k,q≤(Measure.infinitePi (fun _ : Site N=>μ)).real
      (segEvent N (P j) b d H)ᶜ) :
    p*q^k≤(Measure.infinitePi (fun _ : Site N=>μ)).real
      (goodStripFamily N T μ b d K κ z x0 W L ∩ ⋂ j : Fin k,(segEvent N (P j) b d H)ᶜ) := by
  let M := Measure.infinitePi (fun _ : Site N=>μ)
  let G := goodStripFamily N T μ b d K κ z x0 W L
  let E := fun j : Fin k => (segEvent N (P j) b d H)ᶜ
  let F := ⋂ j : Fin k,E j
  have hE (j : Fin k) : IsUpperSet (E j) := (segEvent_lower (P j) b d H).compl
  have hmeas (j : Fin k) : MeasurableSet (E j) := (segEvent_measurable _ _ _ _ _).compl
  have hFup : IsUpperSet F := by
    intro x y hxy hx
    simp only [F,mem_iInter] at hx ⊢
    exact fun j=>hE j hxy (hx j)
  have hFm : MeasurableSet F := MeasurableSet.iInter hmeas
  have hprod : q^k≤∏ j : Fin k,M.real (E j) := by
    simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
      (fun _ _ => hq) (fun j _ => hloss j)
  have hF : q^k≤M.real F := by
    exact hprod.trans (by simpa [F,E] using common_loss_harris (Finset.univ : Finset (Fin k)) μ P b d H)
  have hCorr := AhlbergHoffman.Strict.Percolation.infinitePi_harris
    (fun _ : Site N=>μ) (goodStripFamily_upper N T μ b d K κ z x0 W L) hFup
    (goodStripFamily_measurable N T μ b d K κ z x0 W L) hFm
  exact (mul_le_mul hgood hF (pow_nonneg hq _) measureReal_nonneg).trans hCorr

#print axioms strip_family_and_losses
end KpzJumpAudit.FiniteLPP
