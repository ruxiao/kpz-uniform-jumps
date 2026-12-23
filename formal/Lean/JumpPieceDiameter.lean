import JumpPieceChain

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem PieceChain.radius {S X : ℕ → ℝ} {H R : ℝ} {n i r : ℕ} {L : List (ℕ×ℕ)}
    (hH : 0<H) (hR : 0<R) (h : PieceChain S X H R n i L r)
    (hstep : ∀ k, i≤k → k<n → S (k+1)-S k≤H)
    (hmove : ∀ k, i≤k → k<n → |X (k+1)-X k|≤1) :
    ∀ t,i≤t → t≤n → |X t-X i|≤((L.length:ℝ)+1)*(R+1) := by
  induction h with
  | nil i h =>
    intro t hit htn
    have hu := (RemainderGood.upper hH hR h).2 t hit htn
    simpa using hu.trans (by linarith : R≤R+1)
  | cons i j L r hcomp hj hchain ih =>
    have hi := hcomp.1.le
    have hu := (CompletePiece.upper hH hR hcomp
      (fun k hk hkj => hstep k hk (hkj.trans_le hj)) (fun k hk hkj => hmove k hk (hkj.trans_le hj))).2
    intro t hit htn
    by_cases ht : t≤j
    · exact (hu t hit ht).trans (by simp only [List.length_cons,Nat.cast_add,Nat.cast_one];nlinarith [Nat.cast_nonneg (α := ℝ) L.length])
    · have hrad := ih (fun k hk hkn => hstep k (hi.trans hk) hkn) (fun k hk hkn => hmove k (hi.trans hk) hkn)
        t (by omega) htn
      have he : X t-X i=(X t-X j)+(X j-X i) := by ring
      rw [he]
      have hp := (abs_add_le _ _).trans (add_le_add hrad (hu j hi le_rfl))
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using hp.trans_eq (by ring)

theorem PieceChain.diameter {S X : ℕ → ℝ} {H R : ℝ} {n i r : ℕ} {L : List (ℕ×ℕ)}
    (hH : 0<H) (hR : 0<R) (h : PieceChain S X H R n i L r)
    (hstep : ∀ k, i≤k → k<n → S (k+1)-S k≤H)
    (hmove : ∀ k, i≤k → k<n → |X (k+1)-X k|≤1) :
    ∀ t u,i≤t → t≤n → i≤u → u≤n → |X t-X u|≤2*((L.length:ℝ)+1)*(R+1) := by
  intro t u hit htn hiu hun
  have ht := PieceChain.radius hH hR h hstep hmove t hit htn
  have hu := PieceChain.radius hH hR h hstep hmove u hiu hun
  rw [show X t-X u=(X t-X i)+(X i-X u) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_sub_comm (X i) (X u)];linarith only [ht,hu])

/-- Deterministic implication used in the probability calculation:
a score/diameter excess forces at least one quarter successful
pieces (or a bounded z at short chains). -/
theorem score_diameter_excess_forces_many {S X : ℕ → ℝ} {H R : ℝ} {n i r : ℕ} {L : List (ℕ×ℕ)}
    (hH : 0<H) (hR : 0<R) (h : PieceChain S X H R n i L r)
    (hstep : ∀ k, i≤k → k<n → S (k+1)-S k≤H)
    (hmove : ∀ k, i≤k → k<n → |X (k+1)-X k|≤1)
    (t u : ℕ) (hit : i≤t) (htn : t≤n) (hiu : i≤u) (hun : u≤n)
    (hex : 2*H < S n-S i+(H/(16*(R+1)))*|X t-X u|) :
    (L.length:ℝ)≤4*((L.filter (fun a => decide (-H≤S a.2-S a.1))).length:ℝ) := by
  classical
  have hscore := pieceChain_score_penalty hH hR h hstep hmove
  dsimp only at hscore
  have hdiam := PieceChain.diameter hH hR h hstep hmove t u hit htn hiu hun
  have hpos : 0≤H/(16*(R+1)) := by positivity
  have hdiam' := mul_le_mul_of_nonneg_left hdiam hpos
  have he : (H/(16*(R+1)))*(2*((L.length:ℝ)+1)*(R+1))=H*((L.length:ℝ)+1)/8 := by
    field_simp <;> ring
  rw [he] at hdiam'
  by_contra! hbad
  have hh := mul_lt_mul_of_pos_right hbad hH
  have hlen : 0≤(L.length:ℝ) := Nat.cast_nonneg _
  let k : ℝ := (L.filter (fun a => decide (-H≤S a.2-S a.1))).length
  let l : ℝ := L.length
  change S n-S i≤H*(1+3*k-l) at hscore
  change H/(16*(R+1))*|X t-X u|≤H*(l+1)/8 at hdiam'
  change 4*k*H<l*H at hh
  have hnn : 0≤l*H := mul_nonneg hlen hH.le
  have hb : H*(1+3*k-l)+H*(l+1)/8≤2*H := by nlinarith only [hh,hnn,hH]
  exact (not_lt_of_ge ((add_le_add hscore hdiam').trans hb)) hex

#print axioms PieceChain.diameter
#print axioms score_diameter_excess_forces_many
end KpzJumpAudit.FiniteLPP
