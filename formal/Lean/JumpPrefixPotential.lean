import JumpLowerTail

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit
open LPP.Disjoint
variable {ι P : Type*} [Fintype P] [DecidableEq ι]

def prefixCarrier (layer : ι → ℕ) (path : P → ℕ → ι) (v : ι) : Finset P :=
  Finset.univ.filter fun p => path p (layer v) = v

def prefixDeficit (layer : ι → ℕ) (path : P → ℕ → ι)
    (F : P → ℕ → ℝ) (v : ι) : ℝ :=
  if h : (prefixCarrier layer path v).Nonempty then
    -((prefixCarrier layer path v).sup' h (fun p => F p (layer v)))
  else 0

variable {layer : ι → ℕ} {path : P → ℕ → ι} {F : P → ℕ → ℝ}

theorem prefix_carrier_mem (p : P) (i : ℕ) (h : layer (path p i) = i) :
    p ∈ prefixCarrier layer path (path p i) := by simp [prefixCarrier,h]

theorem deficit_le_neg_prefix (p : P) (i : ℕ) (h : layer (path p i) = i) :
    prefixDeficit layer path F (path p i) ≤ -F p i := by
  have hm := prefix_carrier_mem (layer := layer) (path := path) p i h
  unfold prefixDeficit
  rw [dif_pos ⟨p,hm⟩]
  have hle := Finset.le_sup' (fun q => F q (layer (path p i))) hm
  rw [h] at hle
  exact neg_le_neg (by simpa [h] using hle)

theorem deficit_attained (p : P) (i : ℕ) (h : layer (path p i) = i) :
    ∃ q : P, path q i = path p i ∧
      prefixDeficit layer path F (path p i) = -F q i := by
  have hm := prefix_carrier_mem (layer := layer) (path := path) p i h
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup' (⟨p,hm⟩ :
    (prefixCarrier layer path (path p i)).Nonempty) (fun q => F q (layer (path p i)))
  have hqi : path q i = path p i := by simpa [prefixCarrier,h] using hq
  refine ⟨q,hqi,?_⟩
  unfold prefixDeficit
  rw [dif_pos ⟨p,hm⟩,he,h]

/-- The usual last-passage optimality inequality follows from
splicing a maximizing prefix and a fixed continuation. -/
theorem deficit_segment_bound (n : ℕ)
    (hLayer : ∀ p i, i ≤ n → layer (path p i) = i)
    (hSplice : ∀ p q l m, l ≤ m → m ≤ n → path p l = path q l →
      ∃ r : P, path r m = path p m ∧ F r m = F q l + F p m - F p l)
    (p : P) (l m : ℕ) (hlm : l ≤ m) (hmn : m ≤ n) :
    F p m - F p l ≤ prefixDeficit layer path F (path p l) -
      prefixDeficit layer path F (path p m) := by
  obtain ⟨q,hq,he⟩ := deficit_attained (F := F) p l (hLayer p l (hlm.trans hmn))
  obtain ⟨r,hr,hs⟩ := hSplice p q l m hlm hmn hq.symm
  have hr' := deficit_le_neg_prefix (F := F) r m (hLayer r m hmn)
  rw [hr,hs] at hr'
  linarith only [hr',he]

variable [Fintype ι]

/-- For a finite family of paths with the exact splice identity and
arrival-score representation, a bad terminal value yields k disjoint
certificates. No independent assumption on a deficit potential. -/
theorem low_prefix_certifies (layer : ι → ℕ) (path : P → ℕ → ι)
    (segs : P → Finset (Finset ι)) (offset : P → Finset ι → ℝ)
    (n k : ℕ) (s : ℝ) (hs : 0 < s) (x : ι → ℝᵒᵈ) (F : P → ℕ → ℝ)
    (hLayer : ∀ p i, i ≤ n → layer (path p i) = i)
    (hSplice : ∀ p q l m, l ≤ m → m ≤ n → path p l = path q l →
      ∃ r : P, path r m = path p m ∧ F r m = F q l + F p m - F p l)
    (h0 : ∀ p, F p 0 = 0)
    (hn : ∀ p, F p n ≤ -(2*(k:ℝ))*s)
    (hstep : ∀ p i, i < n → -s ≤ F p (i+1) - F p i)
    (hsegment : ∀ p l m, l < m → m ≤ n → ∃ t ∈ segs p,
      (∀ i ∈ t, ∃ r, l < r ∧ r ≤ m ∧ i = path p r) ∧
      (∑ i ∈ t, OrderDual.ofDual (x i)) - offset p t - s = F p m - F p l) :
    x ∈ multiBox (List.replicate k (badSegments segs offset)) := by
  let D := prefixDeficit layer path F
  refine potential_certifies_bad_segments segs offset path n k s hs x D ?_ ?_ ?_ ?_
  · intro p
    obtain ⟨q,_,he⟩ := deficit_attained (F := F) p 0 (hLayer p 0 (Nat.zero_le n))
    simpa [D,h0 q] using he
  · intro p
    obtain ⟨q,_,he⟩ := deficit_attained (F := F) p n (hLayer p n le_rfl)
    change (2*(k:ℝ))*s ≤ prefixDeficit layer path F (path p n)
    rw [he]
    linarith [hn q]
  · intro p i hi
    have h := deficit_segment_bound (F := F) n hLayer hSplice p i (i+1)
      (Nat.le_succ _) (Nat.succ_le_of_lt hi)
    change D (path p (i+1)) ≤ D (path p i) + s
    linarith only [h,hstep p i hi]
  · intro p l m hlm hmn
    obtain ⟨t,ht,hvisit,hscore⟩ := hsegment p l m hlm hmn
    exact ⟨t,ht,hvisit,hscore.le.trans
      (deficit_segment_bound n hLayer hSplice p l m hlm.le hmn)⟩

/-- Finite-product lower tail from the good-path event. Conditions on
weights can be confined to any almost-sure set G (e.g. [0,1] support).
The probability of bad-segment event is the only stochastic input. -/
theorem low_prefix_probability (μ : ι → Measure ℝᵒᵈ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (layer : ι → ℕ) (path : P → ℕ → ι)
    (segs : P → Finset (Finset ι)) (offset : P → Finset ι → ℝ)
    (n k : ℕ) (s : ℝ) (hs : 0 < s)
    (F : (ι → ℝᵒᵈ) → P → ℕ → ℝ) (G : Set (ι → ℝᵒᵈ))
    (hLayer : ∀ p i, i ≤ n → layer (path p i) = i)
    (hSplice : ∀ x ∈ G, ∀ p q l m, l ≤ m → m ≤ n → path p l = path q l →
      ∃ r : P, path r m = path p m ∧ F x r m = F x q l + F x p m - F x p l)
    (h0 : ∀ x ∈ G, ∀ p, F x p 0 = 0)
    (hstep : ∀ x ∈ G, ∀ p i, i < n → -s ≤ F x p (i+1) - F x p i)
    (hsegment : ∀ x ∈ G, ∀ p l m, l < m → m ≤ n → ∃ t ∈ segs p,
      (∀ i ∈ t, ∃ r, l < r ∧ r ≤ m ∧ i = path p r) ∧
      (∑ i ∈ t, OrderDual.ofDual (x i)) - offset p t - s = F x p m - F x p l) :
    (Measure.infinitePi μ).real {x | x ∈ G ∧ ∀ p, F x p n ≤ -(2*(k:ℝ))*s} ≤
      ((Measure.infinitePi μ).real (badSegments segs offset)) ^ k := by
  refine (measureReal_mono ?_).trans (decreasing_event_repeated_BK μ
    (badSegments_upper segs offset) (badSegments_measurable segs offset) k)
  rintro x ⟨hx,hn⟩
  exact low_prefix_certifies layer path segs offset n k s hs x (F x) hLayer
    (hSplice x hx) (h0 x hx) hn (hstep x hx) (hsegment x hx)

#print axioms low_prefix_probability
end KpzJumpAudit
