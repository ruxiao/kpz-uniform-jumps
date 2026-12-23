import JumpSlabFree
import JumpFarLeftUnion

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def farRightLocal (n : ℕ) (f : Fin (n+1)) (b d u : ℝ) : Set (Site n → ℝᵒᵈ) :=
  {x | ∃ e : Fin (n+1), f.val≤e.val ∧ -u≤endpointScore e x b d}

theorem farRightLocal_measurable (n : ℕ) (f : Fin (n+1)) (b d u : ℝ) :
    MeasurableSet (farRightLocal n f b d u) := by
  have he : farRightLocal n f b d u = ⋃ e : Fin (n+1), ⋃ (_ : f.val≤e.val),
      {x | -u≤endpointScore e x b d} := by ext x; simp [farRightLocal]
  rw [he]
  exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (endpoint_score_measurable e b d)

theorem farRightLocal_law (n : ℕ) (f : Fin (n+1)) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] (b d u : ℝ) :
    (Measure.infinitePi (fun _ : Site n => μ)).real (farRightLocal n f b d u) =
      (Measure.infinitePi (fun _ : Site (n+n) => μ)).real (farUnion n f b d u) := by
  have he : farUnion n f b d u = (wideEnv n 0) ⁻¹' farRightLocal n f b d u := by
    ext x
    change (∃ e : Fin (n+1),f.val ≤ e.val ∧ -u ≤ wideEndpoint n 0 e x b d) ↔
      (∃ e : Fin (n+1),f.val ≤ e.val ∧ -u ≤ endpointScore e (wideEnv n 0 x) b d)
    have hfin (j : Fin (n+1)) : (⟨j.val-(0 : Fin (n+1)).val,by omega⟩ : Fin (n+1))=j := Fin.ext (by simp)
    simp only [wideEndpoint,hfin]
  rw [he,(wideEnv_law n 0 μ).measureReal_preimage (farRightLocal_measurable n f b d u).nullMeasurableSet]

def slabRightUnion (n m : ℕ) (f : Fin (n+1)) (b d u : ℝ) : Set (Site (n+m) → ℝᵒᵈ) :=
  {x | ∃ s : Fin (m+1), ∃ e : Fin (n+m+1),
    m+f.val≤e.val ∧ e.val≤s.val+n ∧ -u≤slabEndpoint n m s e x b d}

def slabLeftUnion (n m : ℕ) (f : Fin (n+1)) (b d u : ℝ) : Set (Site (n+m) → ℝᵒᵈ) :=
  {x | ∃ s : Fin (m+1), ∃ e : Fin (n+m+1),
    s.val≤e.val ∧ e.val≤s.val+n ∧ e.val≤f.val ∧ -u≤slabEndpoint n m s e x b d}

theorem slabRightUnion_measurable (n m : ℕ) (f : Fin (n+1)) (b d u : ℝ) :
    MeasurableSet (slabRightUnion n m f b d u) := by
  have he : slabRightUnion n m f b d u = ⋃ s : Fin (m+1), ⋃ e : Fin (n+m+1),
    ⋃ (_ : m+f.val≤e.val), ⋃ (_ : e.val≤s.val+n),
      {x | -u≤slabEndpoint n m s e x b d} := by ext x; simp [slabRightUnion,and_comm,and_left_comm,and_assoc]
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_le measurable_const (slabEndpoint_measurable n m s e b d)

theorem slabLeftUnion_measurable (n m : ℕ) (f : Fin (n+1)) (b d u : ℝ) :
    MeasurableSet (slabLeftUnion n m f b d u) := by
  have he : slabLeftUnion n m f b d u = ⋃ s : Fin (m+1), ⋃ e : Fin (n+m+1),
    ⋃ (_ : s.val≤e.val), ⋃ (_ : e.val≤s.val+n), ⋃ (_ : e.val≤f.val),
      {x | -u≤slabEndpoint n m s e x b d} := by ext x; simp [slabLeftUnion,and_comm,and_left_comm,and_assoc]
  rw [he]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const (slabEndpoint_measurable n m s e b d)

theorem slabRightUnion_comparison (n m : ℕ) (f c : Fin (n+1)) (hcf : c.val≤f.val)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d A u H : ℝ) (hA : 0<A) (hc : endpointNegMean n c μ b d≤A) :
    let M := Measure.infinitePi (fun _ : Site (n+m) => μ)
    M.real (slabRightUnion n m f b d u) / 2 ≤
    M.real (slabFreeHigh n m b d H) +
      (Measure.infinitePi (fun _ : Site n => μ)).real (farRightLocal n f b d (u+2*A+H)) := by
  dsimp only
  let M := Measure.infinitePi (fun _ : Site (n+m) => μ)
  let a : Fin (m+1) := ⟨m,by omega⟩
  let q : Fin (n+m+1) := ⟨m+c.val,by omega⟩
  let E := slabRightUnion n m f b d u
  let B : Set (Site (n+m) → ℝᵒᵈ) := {x | -(2*A)≤endpointScore c (slabEnv n m a x) b d}
  let G := slabFreeHigh n m b d H
  let V := (slabEnv n m a) ⁻¹' farRightLocal n f b d (u+2*A+H)
  have hmE := slabRightUnion_measurable n m f b d u
  have hmB : MeasurableSet B := measurableSet_le measurable_const ((endpoint_score_measurable c b d).comp (slabEnv_law n m a μ).measurable)
  have hlE : IsLowerSet E := by
    intro x x' hx hx'
    obtain ⟨s,e,h1,h2,hs⟩ := hx'
    exact ⟨s,e,h1,h2,hs.trans (slabEndpoint_antitone n m s e b d hx)⟩
  have hlB : IsLowerSet B := by
    intro x x' hx hx'
    exact hx'.trans (endpointScore_antitone c b d (fun v => hx (translateSite (n+m) 0 a.val n (by omega) (by omega) v)))
  have hH := harris_lower_realProduct μ hlE hlB hmE hmB
  have hB : (1/2:ℝ)≤ M.real B := by
    let U : Set (Site n → ℝᵒᵈ) := {x | -(2*A)≤endpointScore c x b d}
    have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable c b d)
    change (1/2:ℝ)≤ M.real ((slabEnv n m a) ⁻¹' U)
    rw [(slabEnv_law n m a μ).measureReal_preimage hmU.nullMeasurableSet]
    exact preferred_half_of_mean c μ hμ b d A hA hc
  have hs : E∩B ⊆ G∪V := by
    rintro x ⟨hx,hb⟩
    by_cases hg : x∈G
    · exact Or.inl hg
    obtain ⟨s,e,h1,h2,hscore⟩ := hx
    have hsa : s.val≤a.val := by dsimp [a];omega
    have haq : a.val≤q.val := by dsimp [a,q];omega
    have hqe : q.val≤e.val := by dsimp [q];omega
    have hmono := slab_monge n m s a e q hsa haq hqe h2 x b d
    have hb' : -(2*A)≤slabEndpoint n m a q x b d := by
      rw [slabEndpoint_eq n m a q (by dsimp [a,q];omega)]
      have he : (⟨q.val-a.val,by dsimp [a,q];omega⟩ : Fin (n+1))=c := Fin.ext (by dsimp [a,q];omega)
      rw [he];exact hb
    have hh : slabEndpoint n m s q x b d≤freeScore n (slabEnv n m s x) b d :=
      freeScore_ge_endpoint _ _ b d
    have hg' : freeScore n (slabEnv n m s x) b d≤H := le_of_not_gt (fun h => hg ⟨s,h⟩)
    have hgood : -(u+2*A+H)≤slabEndpoint n m a e x b d := by linarith only [hmono,hb',hh,hg',hscore]
    have he : e.val≤a.val+n := h2.trans (by omega)
    rw [slabEndpoint_eq n m a e he] at hgood
    exact Or.inr ⟨⟨e.val-a.val,by omega⟩,by dsimp [a];omega,hgood⟩
  have h1 : M.real E/2 ≤ M.real (E∩B) := by
    have hh := mul_le_mul_of_nonneg_left hB (measureReal_nonneg (μ := M) (s := E))
    change M.real E*M.real B ≤ M.real (E∩B) at hH
    linarith only [hh.trans hH]
  have h2 := (measureReal_mono (μ := M) hs).trans (measureReal_union_le ..)
  have h3 : M.real V = (Measure.infinitePi (fun _ : Site n => μ)).real (farRightLocal n f b d (u+2*A+H)) :=
    (slabEnv_law n m a μ).measureReal_preimage (farRightLocal_measurable n f b d (u+2*A+H)).nullMeasurableSet
  change M.real E/2 ≤ M.real G+_
  linarith only [h1,h2,h3]

#print axioms slabRightUnion_comparison
end KpzJumpAudit.FiniteLPP
