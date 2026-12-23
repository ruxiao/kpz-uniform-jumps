import JumpStationaryWinnerValue
import JumpTerminalFamily

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- One preferred-endpoint lower bound and one spatial output
oscillation control the stationary optimum simultaneously at all
terminals in a W-wide window. -/
theorem stationary_window_lower (N T i c W : ℕ) (hT : T≤N) (hc : c≤T)
    (hi : T≤ i+c) (hpad : i+c+W+T≤N)
    (p q A z : ℝ) (s : State) (h : ∀ x,Update x s)
    (hpreferred : let a := Seg.make N 0 i T c (by omega) (by omega) hc;
      -z*A≤Seg.score a (fromStationary N s) q (p-q))
    (hosc : centeredMax p q (reflectedAt T (i+c)) (1,-1) W s≤z*A) :
    ∀ x : ℕ,i+c≤ x → x≤ i+c+W →
      -2*z*A≤centered p q (reflectedAt T x) (reflectedAt 0 i) s := by
  let Z := pinnedStationaryInput p q i s
  let ω := fromStationary N s
  let a := Seg.make N 0 i T c (by omega) (by omega) hc
  obtain ⟨P,hP⟩ := endpointScore_attained (⟨c,by omega⟩ : Fin (T+1)) (Seg.env a ω) q (p-q)
  have hs : Seg.score a ω q (p-q)=prefixScore (Seg.env a ω) q (p-q) P T := hP
  have hL := Seg.initial_path_dominated a P rfl Z ω q (p-q)
  change Z i+prefixScore (Seg.env a ω) q (p-q) P T≤layerValue Z (rectWeight ω) q (p-q) T (i+c) at hL
  have hZ : Z i=0 := centered_self _ _ _ _
  rw [hZ,zero_add,←hs] at hL
  have hV := stationary_layer_value N T (i+c) i hT hi (by omega) p q s h
  have hbase : -z*A≤centered p q (reflectedAt T (i+c)) (reflectedAt 0 i) s :=
    hpreferred.trans (hL.trans_eq hV)
  intro x hx hx'
  let r := ((i+c:ℕ):ℤ)-(x:ℤ)
  have hr : |r|≤W := by
    unfold r
    rw [abs_le]
    constructor <;> omega
  have he := reflectedAt_diff T (i+c) x
  have hh := le_centeredMax p q (reflectedAt T (i+c)) (1,-1) (k:=W) (i:=r) hr s
  rw [←he] at hh
  have hosc' : |centered p q (reflectedAt T (i+c)) (reflectedAt T x) s|≤z*A := hh.trans hosc
  have hdiff := centered_add p q s (reflectedAt T (i+c)) (reflectedAt T x) (reflectedAt 0 i)
  have hupper := (le_abs_self (centered p q (reflectedAt T (i+c)) (reflectedAt T x) s)).trans hosc'
  linarith only [hbase,hdiff,hupper]

#print axioms stationary_window_lower
end KpzJumpAudit.FiniteLPP
