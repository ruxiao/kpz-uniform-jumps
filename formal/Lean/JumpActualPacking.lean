import JumpPieceCertificate

noncomputable section
open MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

theorem pieceChain_length_excess {S X : ℕ → ℝ} {H R : ℝ} {n i r : ℕ} {L : List (ℕ×ℕ)}
    (hH : 0<H) (hR : 0<R) (h : PieceChain S X H R n i L r)
    (hstep : ∀ k,i≤k → k<n → S (k+1)-S k≤H)
    (hmove : ∀ k,i≤k → k<n → |X (k+1)-X k|≤1)
    (t u L0 : ℕ) (hit : i≤t) (htn : t≤n) (hiu : i≤u) (hun : u≤n)
    (hex : 3*H*L0<S n-S i+(H/(16*(R+1)))*|X t-X u|) :
    L0≤L.length := by
  classical
  have hscore := pieceChain_score_penalty hH hR h hstep hmove
  dsimp only at hscore
  have hdiam := PieceChain.diameter hH hR h hstep hmove t u hit htn hiu hun
  have hdiam' := mul_le_mul_of_nonneg_left hdiam (by positivity : 0≤H/(16*(R+1)))
  have he : (H/(16*(R+1)))*(2*((L.length:ℝ)+1)*(R+1))=H*((L.length:ℝ)+1)/8 := by field_simp <;> ring
  rw [he] at hdiam'
  have hk : ((L.filter (fun a => decide (-H≤S a.2-S a.1))).length:ℝ)≤L.length := by exact_mod_cast List.length_filter_le _ _
  by_contra! hl
  have hl' : (L.length:ℝ)+1≤L0 := by exact_mod_cast (show L.length+1≤L0 by omega)
  have hh := mul_le_mul_of_nonneg_right hk hH.le
  have hh2 := mul_le_mul_of_nonneg_right hl' hH.le
  have hbound : H*(1+3*((L.filter (fun a => decide (-H≤S a.2-S a.1))).length:ℝ)-L.length)+H*((L.length:ℝ)+1)/8≤3*H*L0 := by
    nlinarith only [hh,hh2,hH,mul_nonneg (Nat.cast_nonneg (α := ℝ) L.length) hH.le]
  exact (not_lt_of_ge ((add_le_add hscore hdiam').trans hbound)) hex

/-- Actual packing membership for any path satisfying the deterministic
spatial padding. The l completed pieces and every successful subset
are selected after seeing the weights. No union over time endpoints
or over individual paths appears. -/
theorem actual_path_packedTail {N : ℕ} (T q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (ω : Site N → ℝᵒᵈ) (base : ℤ) (L0 t u : ℕ)
    (hL0 : 0<L0) (ht : t≤Seg.len a) (hu : u≤Seg.len a)
    (hT : Seg.endTime a≤T)
    (hpad : ∀ i,i≤Seg.len a → T≤Seg.startPos a+(vertex p i).2.val ∧ Seg.startPos a+(vertex p i).2.val+T≤N)
    (hvalid : let W := timeWidth T μ b d K
      let v := (preferredPos T μ b d:ℝ)/T
      ∀ i,i≤Seg.len a → cellValid N T q W (cellIndex (8*(q:ℝ)*W) (Seg.pathMoving a p v i)))
    (hbase : let W := timeWidth T μ b d K
      let v := (preferredPos T μ b d:ℝ)/T
      cellIndex (8*(q:ℝ)*W) (Seg.pathMoving a p v 0)=base ∨
      cellIndex (8*(q:ℝ)*W) (Seg.pathMoving a p v 0)=base+1)
    (hR : 1≤8*(q:ℝ)*timeWidth T μ b d K) (hH : 0<η*timeScale T μ b d)
    (hstepH : 1+|b|+|d|≤η*timeScale T μ b d) (hω : ∀ w,OrderDual.ofDual (ω w)≤1)
    (hvel : 0≤(preferredPos T μ b d:ℝ)/T ∧ (preferredPos T μ b d:ℝ)/T≤1)
    (hex : let H := η*timeScale T μ b d
      let R := 8*(q:ℝ)*timeWidth T μ b d K
      let S := prefixScore (Seg.env a ω) b d p
      let X := Seg.pathMoving a p ((preferredPos T μ b d:ℝ)/T)
      3*H*L0<S (Seg.len a)-S 0+(H/(16*(R+1)))*|X t-X u|) :
    ω∈packedTail (indexedCellEvent N T q μ b d K η) L0 base := by
  classical
  dsimp only at hvalid hbase hex
  let n := Seg.len a
  let S := prefixScore (Seg.env a ω) b d p
  let A := timeScale T μ b d
  let H := η*A
  let W := timeWidth T μ b d K
  let R := 8*(q:ℝ)*W
  let v := (preferredPos T μ b d:ℝ)/T
  let X := Seg.pathMoving a p v
  let E := indexedCellEvent N T q μ b d K η
  let C (s : ℕ×ℕ) := cellIndex R (X s.1)
  have hstep : ∀ i : ℕ, 0 ≤ i → i < n → S (i+1)-S i≤H :=
    fun i _ hi => Seg.path_score_step_le a p ω b d H hω hstepH i hi
  have hmove : ∀ i : ℕ, 0 ≤ i → i < n → |X (i+1)-X i|≤1 :=
    fun i _ hi => Seg.pathMoving_step a p v hvel i hi
  have hqW : 0<q*W := by
    by_contra! hh
    have he : (q:ℝ)*W=0 := by exact_mod_cast (show q*W=0 by omega)
    change 1≤8*(q:ℝ)*W at hR
    nlinarith only [he,hR]
  obtain ⟨L,r,hchain⟩ := pieceChain_exists S X H R n 0 (Nat.zero_le _)
  have hl := pieceChain_length_excess hH (by linarith : 0<R) hchain hstep hmove t u L0 (Nat.zero_le _) ht (Nat.zero_le _) hu hex
  have hex' : 2*H<S n-S 0+(H/(16*(R+1)))*|X t-X u| := by
    change 3*H*(L0:ℝ)<S n-S 0+(H/(16*(R+1)))*|X t-X u| at hex
    have hn : (1:ℝ)≤L0 := by exact_mod_cast hL0
    have hh := mul_le_mul_of_nonneg_left hn (by positivity : 0≤3*H)
    linarith only [hh,hex,hH]
  have hmany := score_diameter_excess_forces_many hH (by linarith : 0<R) hchain hstep hmove t u
    (Nat.zero_le _) ht (Nat.zero_le _) hu hex'
  let L' := L.filter (fun a => decide (-H≤S a.2-S a.1))
  let K' := L'.map C
  have hk : L.length≤4*K'.length := by
    change (L.length:ℝ)≤4*(L'.length:ℝ) at hmany
    rw [List.length_map]
    exact_mod_cast hmany
  have hwalk := PieceChain.cellWalks_mem hH hR hchain hstep hmove
  have hwalk' : L.map C∈allWalks L.length base := by
    change L.map C∈cellWalks L.length (cellIndex R (X 0)) at hwalk
    rcases hbase with h | h
    · exact Finset.mem_union.mpr (Or.inl (h ▸ hwalk))
    · exact Finset.mem_union.mpr (Or.inr (h ▸ hwalk))
  have hsubL : L'.Sublist L := List.filter_sublist
  have hsub : K'.Sublist (L.map C) := hsubL.map C
  obtain ⟨_,hrn,_,hall,horder⟩ := PieceChain.bounds hchain
  let τ (s : ℕ×ℕ) : Segment N :=
    if h : s.1≤s.2 ∧ s.2≤n then Seg.subSegment a p s.1 s.2 h.1 h.2 else a
  let Q := L'.map (fun s => (E (C s),τ s))
  have hτ (s : ℕ×ℕ) (hs : s∈L) : Seg.startTime (τ s)=Seg.startTime a+s.1 ∧
      Seg.endTime (τ s)=Seg.startTime a+s.2 := by
    obtain ⟨_,h12,h2,_⟩ := hall s hs
    have hh : s.1≤s.2 ∧ s.2≤n := ⟨h12.le,h2.trans hrn⟩
    simp only [τ,dif_pos hh]
    change Seg.startTime a+s.1=Seg.startTime a+s.1 ∧
      Seg.startTime a+s.1+(s.2-s.1)=Seg.startTime a+s.2
    exact ⟨rfl,by omega⟩
  have hQorder : Q.Pairwise (fun x y => Seg.endTime x.2≤Seg.startTime y.2) := by
    have ho := horder.sublist hsubL
    apply List.pairwise_map.mpr
    apply ho.imp_of_mem
    intro s t hs ht hst
    have hs' : s∈L := (List.mem_filter.mp hs).1
    have ht' : t∈L := (List.mem_filter.mp ht).1
    change Seg.endTime (τ s)≤Seg.startTime (τ t)
    rw [(hτ s hs').2,(hτ t ht').1]
    omega
  have hQcert : ∀ A∈Q,∃ U : Finset (Site N),Witness A.1 ω U ∧
      ∀ w∈U,Seg.startTime A.2<layer w ∧ layer w≤Seg.endTime A.2 := by
    intro Y hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hsL,hsGood⟩ := List.mem_filter.mp hs
    have hsGood' : -H≤S s.2-S s.1 := of_decide_eq_true hsGood
    obtain ⟨_,h12,h2,hcomp⟩ := hall s hsL
    have hh : s.1≤s.2 ∧ s.2≤n := ⟨h12.le,h2.trans hrn⟩
    have hi : s.1≤n := hh.1.trans hh.2
    obtain ⟨U,hU,harr⟩ := piece_cell_certificate T q μ b d K η a p ω s.1 s.2 hh.1 hh.2 hT
      (hpad _ hi) hqW (hvalid _ hi) hcomp hsGood'
    refine ⟨U,hU,?_⟩
    simpa only [τ,dif_pos hh] using harr
  have hbox := disjoint_segment_tests_multiBox ω Q hQorder hQcert
  have hmap : Q.map Prod.fst=K'.map E := by simp [Q,K',List.map_map,Function.comp_def]
  rw [hmap] at hbox
  exact packedTail_mem E L0 L.length base hl (packedEvent_mem E L.length base (L.map C) K' hwalk' hsub hk hbox)

#print axioms actual_path_packedTail
end KpzJumpAudit.FiniteLPP
