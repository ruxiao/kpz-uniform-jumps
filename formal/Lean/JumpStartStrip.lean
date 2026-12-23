import JumpPaddedStrip
import JumpStripPadding

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

def startStripExcess (N T q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ) (x0 : ℝ) (L0 : ℕ) :
    Set (Site N → ℝᵒᵈ) :=
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let R := 8*(q:ℝ)*W
  let H := η*timeScale T μ b d
  {ω | ∃ a : Segment N, ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
    ∃ t u : ℕ, t≤Seg.len a ∧ u≤Seg.len a ∧ Seg.endTime a≤T ∧
      x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+W ∧
      3*H*L0<prefixScore (Seg.env a ω) b d p (Seg.len a)-prefixScore (Seg.env a ω) b d p 0+
        (H/(16*(R+1)))*|Seg.pathMoving a p v t-Seg.pathMoving a p v u|}

theorem startStrip_bound (N T q : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,OrderDual.ofDual w≤1) (b d K η : ℝ)
    (x0 : ℝ) (L0 : ℕ) (hL0 : 0<L0)
    (hq : 1≤q) (hW : 1≤timeWidth T μ b d K)
    (hlo : let W := timeWidth T μ b d K;8*(q:ℝ)*W+2*W+2*T≤x0)
    (hhi : let W := timeWidth T μ b d K;x0+W≤(N:ℝ)-3*T-16*(q:ℝ)*W)
    (hH : 0<η*timeScale T μ b d)
    (hstepH : 1+|b|+|d|≤η*timeScale T μ b d)
    (hvel : 0≤(preferredPos T μ b d:ℝ)/T ∧ (preferredPos T μ b d:ℝ)/T≤1)
    (hprob : ∀ z,(Measure.infinitePi (fun _ : Site N => μ)).real (indexedCellEvent N T q μ b d K η z)≤(1/10^12:ℝ)) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (startStripExcess N T q μ b d K η x0 L0)≤3*(1/100:ℝ)^L0 := by
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let W := timeWidth T μ b d K
  let base := cellIndex (8*(q:ℝ)*W) x0
  have hR : 1≤8*(q:ℝ)*W := by
    have h1 : (1:ℝ)≤q := by exact_mod_cast hq
    have h2 : (1:ℝ)≤W := by exact_mod_cast hW
    nlinarith [mul_nonneg (show (0:ℝ)≤q-1 by linarith) (show (0:ℝ)≤(W:ℝ)-1 by linarith)]
  have hsub : startStripExcess N T q μ b d K η x0 L0⊆paddedStripExcess N T q μ b d K η base L0 := by
    rintro ω ⟨a,p,t,u,ht,hu,hT,hx0,hx1,hex⟩
    obtain ⟨hpad,hcell,hbase⟩ := stripPadding N T q μ b d K a p x0 hT hvel hq hW hlo hhi ⟨hx0,hx1⟩
    exact ⟨a,p,t,u,ht,hu,hT,hpad,hcell,hbase,hex⟩
  exact (measureReal_mono (μ := M) hsub).trans (paddedStrip_bound N T q μ hμ b d K η base L0 hL0 hR hH hstepH hvel hprob)

#print axioms startStrip_bound
end KpzJumpAudit.FiniteLPP
