import JumpActualSplitEncoding

noncomputable section
open Classical LPP
namespace KpzJumpAudit

theorem reverseTrace_eq_middle {p q : ℕ→ℤ} {a b : ℕ} (hab:a≤b)
    (h:reverseTrace p a b=reverseTrace q a b) :
    ∀ v,a≤v→v≤b→p v=q v := by
  intro v hv₁ hv₂
  have hp : b-v<(reverseTrace p a b).length := by rw [reverseTrace_length];omega
  have hq : b-v<(reverseTrace q a b).length := by rw [reverseTrace_length];omega
  have H : (reverseTrace p a b)[b-v]=(reverseTrace q a b)[b-v] :=
    getElem_congr (i:=b-v) (j:=b-v) h rfl hp
  simpa only [reverseTrace,List.getElem_ofFn,show b-(b-v)=v by omega] using H

theorem reverseTrace_roots (p : ℕ→ℤ) (a b : ℕ) :
    (reverseTrace p a b).take 1=[p b] := by
  simp [reverseTrace,List.ofFn_succ]

/-- The number of actual occupied terminal sites plus distinct split
sites is bounded by the number of middle restrictions. The depth
coordinate k of each split corresponds injectively to time b−k. -/
theorem actual_occupied_and_split_bound (S : Finset (ℕ→ℤ)) (a b : ℕ)
    (hab:a≤b)
    (hdistinct : ∀ p∈S,∀ q∈S,(∀ v,a≤v→v≤b→p v=q v)→p=q) :
    (S.image fun p=>p b).card+
      (splitSites (S.image fun P=>reverseTrace P a b) (b-a)).card≤S.card := by
  have H := actual_split_count_bound S a b
  have hroot : suffixLevels (S.image fun P=>reverseTrace P a b) 0 =
      (S.image fun p=>p b).image (fun x=>[x]) := by
    unfold suffixLevels
    rw [Finset.image_image,Finset.image_image]
    congr 1
    funext p
    exact reverseTrace_roots p a b
  have hcard : ((S.image fun p=>p b).image (fun x=>[x])).card=(S.image fun p=>p b).card :=
    Finset.card_image_of_injective _ (by intro x y h;simpa using h)
  have htrace : (S.image fun P=>reverseTrace P a b).card=S.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    exact hdistinct p hp q hq (reverseTrace_eq_middle hab he)
  rwa [hroot,hcard,htrace] at H

#print axioms actual_occupied_and_split_bound
end KpzJumpAudit
