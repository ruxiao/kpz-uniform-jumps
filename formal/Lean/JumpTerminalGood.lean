import JumpTerminalFamily

noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The good event for §14.2 controls both maxima, every maximizing
endpoint and every maximizing path (without uniqueness). -/
theorem terminal_good_bounds {N T t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (htT : t+h≤ T) (hT : 0<T) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (p q K κ x0 z : ℝ) (hK : 3≤K) (hκ : 0<κ) (hz : 0≤z)
    (s : State) (useInput : Bool)
    (hstrip : fromStationary N s ∉ normalizedTerminalStrip N T μ q (p-q) K κ x0 z)
    (hbar : s ∉ directionalBarrierEvent p q (reflectedAt t (j-preferredPos h μ q (p-q))) (1,-1)
      (timeWidth T μ q (p-q) K) (timeScale T μ q (p-q)) (κ/4) z)
    (hwindow : let v := (preferredPos T μ q (p-q):ℝ)/T
      x0≤(j:ℝ)-v*(t+h) ∧ (j:ℝ)-v*(t+h)≤x0+timeWidth T μ q (p-q) K)
    (hlower : Seg.score (terminalSeg N t h j ht hj hpad (preferredY h μ q (p-q)))
      (fromStationary N s) q (p-q)≥ -z*timeScale T μ q (p-q)) :
    let A := timeScale T μ q (p-q)
    let W := timeWidth T μ q (p-q) K
    let v := (preferredPos T μ q (p-q):ℝ)/T
    let M := terminalMaxScore ht hj hpad p q μ useInput s;
    -z≤ M/A ∧ M/A≤ 2*z+κ/2 ∧
      (∀ (y : Fin (h+1)) (P : Path h y),
        let a := terminalSeg N t h j ht hj hpad y;
        terminalScore ht hj hpad p q μ useInput s y=M →
        prefixScore (Seg.env a (fromStationary N s)) q (p-q) P h=Seg.score a (fromStationary N s) q (p-q) →
        ∀ i j' : ℕ, i≤ h → j'≤ h →
          |Seg.pathMoving a P v i - Seg.pathMoving a P v j'| ≤ (6*z/κ+1)*W) := by
  let A := timeScale T μ q (p-q)
  let W := timeWidth T μ q (p-q) K
  let v := (preferredPos T μ q (p-q):ℝ)/T
  let M := terminalMaxScore ht hj hpad p q μ useInput s
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ q (p-q))
  have hW : 0<(W:ℝ) := by exact_mod_cast timeWidth_pos T μ hμ q (p-q) K (by linarith : 1≤K)
  have hlow : -z≤ M/A := by
    apply (le_div_iff₀ hA).2
    have H := terminalScore_le_max ht hj hpad p q μ useInput s (preferredY h μ q (p-q))
    rw [terminal_preferred_no_input] at H
    exact hlower.trans H
  have hpen (y : Fin (h+1)) (P : Path h y)
      (he : prefixScore (Seg.env (terminalSeg N t h j ht hj hpad y) (fromStationary N s)) q (p-q) P h=
        Seg.score (terminalSeg N t h j ht hj hpad y) (fromStationary N s) q (p-q))
      (i j' : ℕ) (hi : i≤ h) (hj' : j'≤ h) :
      let a := terminalSeg N t h j ht hj hpad y
      terminalScore ht hj hpad p q μ useInput s y/A+
        (κ/2)*|Seg.pathMoving a P v i-Seg.pathMoving a P v j'|/W≤ 2*z+κ/2 := by
    let a := terminalSeg N t h j ht hj hpad y
    let P' : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ := P
    have ha : Seg.len a=h := rfl
    have hta : Seg.endTime a≤ T := htT
    have hlast : Seg.pathMoving a P' v (Seg.len a)=(j:ℝ)-v*(t+h) := by
      rw [Seg.pathMoving_last a P' v,terminalSeg_end]
      change (j:ℝ)-v*((t+h:ℕ):ℝ)=_
      push_cast
      rfl
    have hw : x0≤Seg.pathMoving a P' v (Seg.len a) ∧
      Seg.pathMoving a P' v (Seg.len a)≤x0+W := by rw [hlast];exact hwindow
    have hc : j-preferredPos h μ q (p-q)+preferredPos h μ q (p-q)=Seg.endPos a := by
      rw [terminalSeg_end]
      have H := preferredPos_le h μ q (p-q)
      omega
    cases useInput
    · have H := terminal_path_penalized T h μ hμ q (p-q) K κ x0 z hK hκ hz hT
        (fromStationary N s) hstrip a P' ha hta hw 0
        (by simp;positivity) i j' hi hj'
      change (prefixScore (Seg.env a (fromStationary N s)) q (p-q) P h+0)/A+_≤ _ at H
      rw [he] at H
      exact H
    · have H := stationary_terminal_penalized T h μ hμ p q K κ x0 z hK hκ hz hT
        s a (j-preferredPos h μ q (p-q)) P' ha hta hc hstrip hbar hw i j' hi hj'
      change (prefixScore (Seg.env a (fromStationary N s)) q (p-q) P h+_)/A+_≤ _ at H
      rw [he] at H
      exact H
  refine ⟨hlow,?_,?_⟩
  · obtain ⟨y,_,hy⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (h+1))).Nonempty)
      (terminalScore ht hj hpad p q μ useInput s)
    let a := terminalSeg N t h j ht hj hpad y
    obtain ⟨P,hP⟩ := endpointScore_attained y (Seg.env a (fromStationary N s)) q (p-q)
    have H := hpen y P hP.symm 0 0 (Nat.zero_le _) (Nat.zero_le _)
    change terminalScore ht hj hpad p q μ useInput s y/A+_≤ _ at H
    simpa [terminalMaxScore,hy] using H
  · intro y P a hmax hscore i j' hi hj'
    have H := hpen y P hscore i j' hi hj'
    change terminalScore ht hj hpad p q μ useInput s y/A+
      (κ/2)*|Seg.pathMoving a P v i-Seg.pathMoving a P v j'|/W≤ 2*z+κ/2 at H
    rw [hmax] at H
    have hD : κ/2*|Seg.pathMoving a P v i-Seg.pathMoving a P v j'|/W≤3*z+κ/2 := by linarith only [H,hlow]
    have HH := (div_le_iff₀ hW).mp hD
    have HHH := (le_div_iff₀ (by positivity : 0<κ/2)).mpr (by simpa only [mul_comm (κ/2) _] using HH)
    convert HHH using 1
    field_simp
    ring

#print axioms terminal_good_bounds
end KpzJumpAudit.FiniteLPP
