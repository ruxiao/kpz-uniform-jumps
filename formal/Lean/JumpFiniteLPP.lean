import JumpPrefixPotential
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace KpzJumpAudit.FiniteLPP

/-- Paths in antidiagonal coordinates (time, horizontal displacement).
They start at (0,0), end at (n,y), and take increments (1,0) or (1,1). -/
def Admissible (n : ℕ) (y : Fin (n+1)) (p : Fin (n+1) → Fin (n+1)) : Prop :=
  p 0 = 0 ∧ p (Fin.last n) = y ∧
  ∀ i : Fin n, (p (Fin.castSucc i)).val ≤ (p i.succ).val ∧
    (p i.succ).val ≤ (p (Fin.castSucc i)).val + 1

abbrev Path (n : ℕ) (y : Fin (n+1)) :=
  {p : Fin (n+1) → Fin (n+1) // Admissible n y p}

noncomputable instance (n : ℕ) (y : Fin (n+1)) : Fintype (Path n y) := by
  classical
  exact Fintype.ofFinite _

abbrev Site (n : ℕ) := Fin (n+1) × Fin (n+1)

def time (n : ℕ) (i : ℕ) : Fin (n+1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right ..)⟩

def vertex {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) : Site n :=
  (time n i,p.val (time n i))

def layer {n : ℕ} (v : Site n) : ℕ := v.1.val

theorem layer_vertex {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) (hi : i ≤ n) :
    layer (vertex p i) = i := min_eq_left hi

theorem time_val {n i : ℕ} (hi : i ≤ n) : (time n i).val = i := min_eq_left hi

theorem vertex_step {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i : ℕ) (hi : i < n) :
    (vertex p i).2.val ≤ (vertex p (i+1)).2.val ∧
      (vertex p (i+1)).2.val ≤ (vertex p i).2.val+1 := by
  let j : Fin n := ⟨i,hi⟩
  have h₁ : time n i = Fin.castSucc j := Fin.ext (time_val hi.le)
  have h₂ : time n (i+1) = j.succ := Fin.ext (time_val (Nat.succ_le_of_lt hi))
  simpa [vertex,h₁,h₂] using p.property.2.2 j

/-- Splice q up to l and p after l. The equal value at l is
important: the switch does not introduce a non-nearest-neighbor edge. -/
def splice {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    (l : ℕ) (hl : l ≤ n) (he : vertex p l = vertex q l) : Path n y := by
  let f := fun i : Fin (n+1) => if i.val ≤ l then q.val i else p.val i
  have hEq : p.val (time n l) = q.val (time n l) := congrArg Prod.snd he
  refine ⟨f,?_⟩
  refine ⟨?_,?_,?_⟩
  · simpa [f] using q.property.1
  · by_cases hh : n ≤ l
    · have htime : time n l = Fin.last n := Fin.ext (by simp [time,min_eq_right hh])
      have hEq' : q.val (Fin.last n) = p.val (Fin.last n) := by simpa [htime] using hEq.symm
      simpa [f,hh,hEq'] using p.property.2.1
    · simpa [f,hh] using p.property.2.1
  · intro i
    by_cases hl₁ : i.val+1 ≤ l
    · have hl₀ : i.val ≤ l := by omega
      simpa [f,hl₀,hl₁] using q.property.2.2 i
    · by_cases hl₀ : i.val ≤ l
      · have hi : i.val = l := by omega
        have ht : Fin.castSucc i = time n l := Fin.ext (by simp [time,hi,hl])
        have hv : p.val (Fin.castSucc i) = q.val (Fin.castSucc i) := by simpa [ht] using hEq
        simpa [f,hl₀,hl₁,← hv] using p.property.2.2 i
      · simpa [f,hl₀,hl₁] using p.property.2.2 i

theorem splice_vertex_left {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    {l : ℕ} (hl : l ≤ n) (he : vertex p l = vertex q l)
    (i : ℕ) (hi : i ≤ l) : vertex (splice p q l hl he) i = vertex q i := by
  have h : (time n i).val ≤ l := (min_le_left ..).trans hi
  simp [splice,vertex,h]

theorem splice_vertex_right {n : ℕ} {y z : Fin (n+1)} (p : Path n y) (q : Path n z)
    {l : ℕ} (hl : l ≤ n) (he : vertex p l = vertex q l)
    (i : ℕ) (hi : l ≤ i) (hin : i ≤ n) : vertex (splice p q l hl he) i = vertex p i := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have h : ¬ (time n i).val ≤ l := by rw [time_val hin]; omega
    simp [splice,vertex,h]
  · rw [splice_vertex_left p q hl he l le_rfl,← he]

/-- Centered arrival score of the step from i to i+1. -/
def stepScore {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d : ℝ) (p : Path n y) (i : ℕ) : ℝ :=
  OrderDual.ofDual (x (vertex p (i+1))) - b -
    d * ((vertex p (i+1)).2.val - (vertex p i).2.val : ℝ)

/-- Prefix arrival score (starting site not counted). -/
def prefixScore {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d : ℝ) (p : Path n y) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, stepScore x b d p j

theorem prefix_zero {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d : ℝ) (p : Path n y) : prefixScore x b d p 0 = 0 := by
  simp [prefixScore]

theorem prefix_succ_sub {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d : ℝ) (p : Path n y) (i : ℕ) :
    prefixScore x b d p (i+1) - prefixScore x b d p i = stepScore x b d p i := by
  simp [prefixScore,Finset.sum_range_succ]

theorem prefix_segment {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d : ℝ) (p : Path n y) (l m : ℕ) (hlm : l ≤ m) :
    prefixScore x b d p m - prefixScore x b d p l =
      ∑ j ∈ Finset.Ico l m, stepScore x b d p j := by
  rw [prefixScore,prefixScore,Finset.sum_Ico_eq_sub _ hlm]

theorem prefix_splice {n : ℕ} {y z : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d : ℝ) (p : Path n y) (q : Path n z) (l m : ℕ) (hlm : l ≤ m) (hmn : m ≤ n)
    (he : vertex p l = vertex q l) :
    ∃ r : Path n y, vertex r m = vertex p m ∧
      prefixScore x b d r m = prefixScore x b d q l + prefixScore x b d p m - prefixScore x b d p l := by
  let r := splice p q l (hlm.trans hmn) he
  have hleft : prefixScore x b d r l = prefixScore x b d q l := by
    unfold prefixScore
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp [stepScore,r,splice_vertex_left p q _ he i hi'.le,
      splice_vertex_left p q _ he (i+1) (Nat.succ_le_of_lt hi')]
  have hright : (∑ i ∈ Finset.Ico l m, stepScore x b d r i) =
      ∑ i ∈ Finset.Ico l m, stepScore x b d p i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Ico.mp hi
    simp [stepScore,r,splice_vertex_right p q _ he i hi'.1 (hi'.2.le.trans hmn),
      splice_vertex_right p q _ he (i+1) (hi'.1.trans (Nat.le_succ _)) ((Nat.succ_le_of_lt hi'.2).trans hmn)]
  refine ⟨r,splice_vertex_right p q _ he m hlm hmn,?_⟩
  rw [← prefix_segment x b d r l m hlm,← prefix_segment x b d p l m hlm,hleft] at hright
  linarith

/-- Exact set of arrival sites on a segment. -/
def segmentSites {n : ℕ} {y : Fin (n+1)} (p : Path n y) (l m : ℕ) : Finset (Site n) :=
  (Finset.Ico l m).image fun j => vertex p (j+1)

def segmentFamily {n : ℕ} {y : Fin (n+1)} (p : Path n y) : Finset (Finset (Site n)) :=
  (Finset.univ : Finset (Fin (n+1) × Fin (n+1))).image
    fun z => segmentSites p z.1.val z.2.val

/-- Centering contribution on a single arrival site along p. -/
def sitePenalty {n : ℕ} {y : Fin (n+1)} (b d : ℝ) (p : Path n y) (v : Site n) : ℝ :=
  b + d * (v.2.val - (vertex p (v.1.val-1)).2.val : ℝ)

def segmentOffset {n : ℕ} {y : Fin (n+1)} (b d s : ℝ) (p : Path n y)
    (t : Finset (Site n)) : ℝ :=
  (∑ v ∈ t, sitePenalty b d p v) - s

theorem segment_visitor {n : ℕ} {y : Fin (n+1)} (p : Path n y)
    (l m : ℕ) (v : Site n) (hv : v ∈ segmentSites p l m) :
    ∃ r, l < r ∧ r ≤ m ∧ v = vertex p r := by
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hv
  have h := Finset.mem_Ico.mp hj
  exact ⟨j+1,by omega,by omega,he.symm⟩

theorem segment_score_identity {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d s : ℝ) (p : Path n y) (l m : ℕ) (hlm : l ≤ m) (hmn : m ≤ n) :
    (∑ v ∈ segmentSites p l m, OrderDual.ofDual (x v)) -
      segmentOffset b d s p (segmentSites p l m) - s =
      prefixScore x b d p m - prefixScore x b d p l := by
  have hinj : ∀ a ∈ Finset.Ico l m, ∀ c ∈ Finset.Ico l m,
      vertex p (a+1) = vertex p (c+1) → a = c := by
    intro a ha c hc he
    have ha' := (Nat.succ_le_of_lt (Finset.mem_Ico.mp ha).2).trans hmn
    have hc' := (Nat.succ_le_of_lt (Finset.mem_Ico.mp hc).2).trans hmn
    have h := congrArg layer he
    rw [layer_vertex p _ ha',layer_vertex p _ hc'] at h
    omega
  have hsum : (∑ v ∈ segmentSites p l m, (OrderDual.ofDual (x v) - sitePenalty b d p v)) =
      ∑ i ∈ Finset.Ico l m, stepScore x b d p i := by
    unfold segmentSites
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2).trans hmn
    have h : (vertex p (i+1)).1.val = i+1 := layer_vertex p (i+1) hi'
    have hp : (vertex p (i+1)).1.val - 1 = i := by omega
    simp only [sitePenalty,stepScore,hp]
    ring
  rw [prefix_segment x b d p l m hlm]
  rw [Finset.sum_sub_distrib] at hsum
  unfold segmentOffset
  linarith only [hsum]

theorem prefix_step_bound {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d s : ℝ) (p : Path n y) (i : ℕ) (hi : i < n)
    (hx : ∀ v, 0 ≤ OrderDual.ofDual (x v)) (hs : |b| + |d| ≤ s) :
    -s ≤ prefixScore x b d p (i+1) - prefixScore x b d p i := by
  rw [prefix_succ_sub]
  obtain ⟨h₀,h₁⟩ := vertex_step p i hi
  have h₀' : (0:ℝ) ≤ (vertex p (i+1)).2.val - (vertex p i).2.val := by
    exact sub_nonneg.mpr (by exact_mod_cast h₀)
  have h₁' : ((vertex p (i+1)).2.val - (vertex p i).2.val : ℝ) ≤ 1 := by
    have hh : ((vertex p (i+1)).2.val : ℝ) ≤ (vertex p i).2.val + 1 := by exact_mod_cast h₁
    linarith
  have hmul : d * ((vertex p (i+1)).2.val - (vertex p i).2.val : ℝ) ≤ |d| := by
    calc
      _ ≤ |d| * ((vertex p (i+1)).2.val - (vertex p i).2.val : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h₀'
      _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left h₁' (abs_nonneg _)
      _ = |d| := mul_one _
  unfold stepScore
  linarith only [hx (vertex p (i+1)),le_abs_self b,hmul,hs]

/-- Real finite-square LPP BK lower tail, directly on lattice paths. -/
theorem finite_lpp_bad_segment_BK {n : ℕ} (y : Fin (n+1))
    (μ : Site n → Measure ℝᵒᵈ) [∀ i, IsProbabilityMeasure (μ i)]
    (b d s : ℝ) (hs : 0 < s) (hs' : |b| + |d| ≤ s) (k : ℕ)
    (hμ : ∀ v, ∀ᵐ w ∂μ v, 0 ≤ OrderDual.ofDual w) :
    (Measure.infinitePi μ).real
      {x | ∀ p : Path n y, prefixScore x b d p n ≤ -(2*(k:ℝ))*s} ≤
      ((Measure.infinitePi μ).real (badSegments (segmentFamily (n := n) (y := y))
        (segmentOffset b d s))) ^ k := by
  let G : Set (Site n → ℝᵒᵈ) := {x | ∀ v, 0 ≤ OrderDual.ofDual (x v)}
  have hG : ∀ᵐ x ∂Measure.infinitePi μ, x ∈ G := by
    refine ae_all_iff.mpr fun v => ?_
    exact (measurePreserving_eval_infinitePi μ v).quasiMeasurePreserving.ae (hμ v)
  have he : (Measure.infinitePi μ).real
      {x | ∀ p : Path n y, prefixScore x b d p n ≤ -(2*(k:ℝ))*s} =
      (Measure.infinitePi μ).real
        {x | x ∈ G ∧ ∀ p : Path n y, prefixScore x b d p n ≤ -(2*(k:ℝ))*s} := by
    unfold Measure.real
    congr 1
    apply measure_congr
    filter_upwards [hG] with x hx
    simp [hx]
  rw [he]
  refine low_prefix_probability μ layer vertex segmentFamily (segmentOffset b d s)
    n k s hs (fun x p i => prefixScore x b d p i) G
    layer_vertex ?_ ?_ ?_ ?_
  · intro x _ p q l m hlm hmn hEq
    exact prefix_splice x b d p q l m hlm hmn hEq
  · intro x _ p
    exact prefix_zero x b d p
  · intro x hx p i hi
    exact prefix_step_bound x b d s p i hi hx hs'
  · intro x _ p l m hlm hmn
    refine ⟨segmentSites p l m, ?_,segment_visitor p l m,
      segment_score_identity x b d s p l m hlm.le hmn⟩
    exact Finset.mem_image.mpr ⟨(⟨l,Nat.lt_succ_of_le (hlm.le.trans hmn)⟩,
      ⟨m,Nat.lt_succ_of_le hmn⟩),Finset.mem_univ _,rfl⟩

#print axioms finite_lpp_bad_segment_BK
/-- The prefix score is exactly sum of arrival weights minus bt+dx. -/
theorem prefix_plane {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d : ℝ) (p : Path n y) (i : ℕ) (hi : i ≤ n) :
    prefixScore x b d p i =
      (∑ j ∈ Finset.range i, OrderDual.ofDual (x (vertex p (j+1)))) -
        b * (i:ℝ) - d * (vertex p i).2.val := by
  induction i with
  | zero =>
    have h0 : (vertex p 0).2.val = 0 := by simp [vertex,time,p.property.1]
    simp [prefixScore,h0]
  | succ i ih =>
    have hi' : i ≤ n := (Nat.le_succ i).trans hi
    rw [prefixScore,Finset.sum_range_succ]
    change prefixScore x b d p i + stepScore x b d p i = _
    rw [ih hi',Finset.sum_range_succ]
    unfold stepScore
    push_cast
    ring

/-- There is always a feasible path, e.g. make horizontal moves first. -/
def horizontalFirst (n : ℕ) (y : Fin (n+1)) : Path n y := by
  let f := fun i : Fin (n+1) => (⟨min i.val y.val,
    lt_of_le_of_lt (min_le_right ..) y.isLt⟩ : Fin (n+1))
  refine ⟨f,?_,?_,?_⟩
  · simp [f]
  · apply Fin.ext
    have hy : y.val ≤ n := Nat.le_of_lt_succ y.isLt
    simp [f,min_eq_right hy]
  · intro i
    change min i.val y.val ≤ min (i.val+1) y.val ∧
      min (i.val+1) y.val ≤ min i.val y.val+1
    omega

def endpointScore {n : ℕ} (y : Fin (n+1)) (x : Site n → ℝᵒᵈ) (b d : ℝ) : ℝ :=
  (Finset.univ : Finset (Path n y)).sup' ⟨horizontalFirst n y,Finset.mem_univ _⟩
    (fun p => prefixScore x b d p n)

theorem endpointScore_le_iff {n : ℕ} (y : Fin (n+1)) (x : Site n → ℝᵒᵈ)
    (b d a : ℝ) : endpointScore y x b d ≤ a ↔ ∀ p : Path n y, prefixScore x b d p n ≤ a := by
  constructor
  · intro h p
    exact (show prefixScore x b d p n ≤ endpointScore y x b d from
      Finset.le_sup' (s := Finset.univ) (fun p : Path n y => prefixScore x b d p n) (Finset.mem_univ p)).trans h
  · intro h
    obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup'
      (⟨horizontalFirst n y,Finset.mem_univ _⟩ : (Finset.univ : Finset (Path n y)).Nonempty)
      (fun p => prefixScore x b d p n)
    exact (show endpointScore y x b d = prefixScore x b d p n from hp).le.trans (h p)

theorem endpointScore_attained {n : ℕ} (y : Fin (n+1)) (x : Site n → ℝᵒᵈ)
    (b d : ℝ) : ∃ p : Path n y, endpointScore y x b d = prefixScore x b d p n := by
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup'
    (⟨horizontalFirst n y,Finset.mem_univ _⟩ : (Finset.univ : Finset (Path n y)).Nonempty)
    (fun p => prefixScore x b d p n)
  exact ⟨p,hp⟩

theorem badSegments_iff {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d s : ℝ) (hs : 0 < s) :
    x ∈ badSegments (segmentFamily (n := n) (y := y)) (segmentOffset b d s) ↔
      ∀ p : Path n y, ∃ l m : ℕ, l < m ∧ m ≤ n ∧
        prefixScore x b d p m - prefixScore x b d p l ≤ -s := by
  constructor
  · intro hx p
    obtain ⟨t,ht,hsum⟩ := hx p
    obtain ⟨⟨l,m⟩,_,rfl⟩ := Finset.mem_image.mp ht
    have hlm : l.val < m.val := by
      by_contra! hh
      have hempty : segmentSites p l.val m.val = ∅ := by
        simp [segmentSites,Finset.Ico_eq_empty_of_le hh]
      rw [hempty] at hsum
      simp [segmentOffset] at hsum
      linarith
    have hmn : m.val ≤ n := Nat.le_of_lt_succ m.isLt
    have hid := segment_score_identity x b d s p l.val m.val hlm.le hmn
    exact ⟨l.val,m.val,hlm,hmn,by linarith only [hsum,hid]⟩
  · intro hx p
    obtain ⟨l,m,hlm,hmn,hscore⟩ := hx p
    refine ⟨segmentSites p l m, ?_,?_⟩
    · exact Finset.mem_image.mpr ⟨(⟨l,Nat.lt_succ_of_le (hlm.le.trans hmn)⟩,
        ⟨m,Nat.lt_succ_of_le hmn⟩),Finset.mem_univ _,rfl⟩
    · have hid := segment_score_identity x b d s p l m hlm.le hmn
      linarith only [hscore,hid]

/-- An endpoint score at least -u and small prefix/suffix maxima for
the selected maximizing path ensure every segment beats -s. -/
theorem good_path_from_prefix_suffix {n : ℕ} {y : Fin (n+1)} (x : Site n → ℝᵒᵈ)
    (b d s u H : ℝ) (hs : 0 < s) (hsmall : u + 2*H < s)
    (hend : -u ≤ endpointScore y x b d)
    (hprefix : ∀ p : Path n y, ∀ i ≤ n, prefixScore x b d p i ≤ H)
    (hsuffix : ∀ p : Path n y, ∀ i ≤ n,
      prefixScore x b d p n - prefixScore x b d p i ≤ H) :
    x ∉ badSegments (segmentFamily (n := n) (y := y)) (segmentOffset b d s) := by
  intro hx
  obtain ⟨p,hp⟩ := endpointScore_attained y x b d
  obtain ⟨l,m,hlm,hmn,hbad⟩ := (badSegments_iff x b d s hs).mp hx p
  have hleft := hprefix p l (hlm.le.trans hmn)
  have hright := hsuffix p m hmn
  linarith only [hend,hp,hbad,hleft,hright,hsmall]

theorem endpoint_bad_segment_BK {n : ℕ} (y : Fin (n+1))
    (μ : Site n → Measure ℝᵒᵈ) [∀ i, IsProbabilityMeasure (μ i)]
    (b d s : ℝ) (hs : 0 < s) (hs' : |b| + |d| ≤ s) (k : ℕ)
    (hμ : ∀ v, ∀ᵐ w ∂μ v, 0 ≤ OrderDual.ofDual w) :
    (Measure.infinitePi μ).real
      {x | endpointScore y x b d ≤ -(2*(k:ℝ))*s} ≤
      ((Measure.infinitePi μ).real (badSegments (segmentFamily (n := n) (y := y))
        (segmentOffset b d s))) ^ k := by
  simpa only [endpointScore_le_iff] using finite_lpp_bad_segment_BK y μ b d s hs hs' k hμ

#print axioms prefix_plane
#print axioms badSegments_iff
#print axioms good_path_from_prefix_suffix
#print axioms endpoint_bad_segment_BK
end KpzJumpAudit.FiniteLPP
