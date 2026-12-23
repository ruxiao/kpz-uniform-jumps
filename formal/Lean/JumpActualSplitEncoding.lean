import JumpActualGeodesicPacking
import JumpSuffixSplitSites
import Mathlib.Data.List.OfFn

noncomputable section
open Classical LPP
namespace KpzJumpAudit

def reverseTrace (p : ℕ→ℤ) (a b : ℕ) : List ℤ :=
  List.ofFn fun i : Fin (b-a+1)=>p (b-i.val)

theorem reverseTrace_length (p : ℕ→ℤ) (a b : ℕ) :
    (reverseTrace p a b).length=b-a+1 := by simp [reverseTrace]

theorem reverseTrace_take_agree (p q : ℕ→ℤ) (a b k : ℕ) (hk:k≤b-a)
    (H : ∀ i≤k,p (b-i)=q (b-i)) :
    (reverseTrace p a b).take (k+1)=(reverseTrace q a b).take (k+1) := by
  apply List.ext_getElem
  · simp [reverseTrace]
  · intro i hi hj
    simp only [List.length_take,reverseTrace_length] at hi
    have h := H i (by omega)
    simpa only [List.getElem_take,List.getElem_ofFn,reverseTrace] using h

theorem reverseTrace_take_differ (p q : ℕ→ℤ) (a b k : ℕ) (hk:k<b-a)
    (hne:p (b-(k+1))≠q (b-(k+1))) :
    (reverseTrace p a b).take (k+2)≠(reverseTrace q a b).take (k+2) := by
  intro he
  have hp : k+1<((reverseTrace p a b).take (k+2)).length := by
    simp only [List.length_take,reverseTrace_length]
    omega
  have hq : k+1<((reverseTrace q a b).take (k+2)).length := by simpa only [←he] using hp
  have h : ((reverseTrace p a b).take (k+2))[k+1]=((reverseTrace q a b).take (k+2))[k+1] := by
    exact getElem_congr (i:=k+1) (j:=k+1) he rfl hp
  apply hne
  simpa only [List.getElem_take,reverseTrace,List.getElem_ofFn] using h

theorem reverseTrace_last (p : ℕ→ℤ) (a b k : ℕ) (hk:k≤b-a) :
    ((reverseTrace p a b).take (k+1)).getLastD 0=p (b-k) := by
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?]
  have hl : ((reverseTrace p a b).take (k+1)).length=k+1 := by
    simp only [List.length_take,reverseTrace_length]
    omega
  rw [hl,show k+1-1=k by omega,List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some,List.getElem_take,reverseTrace,List.getElem_ofFn]

/-- The split-site assertion of Lemma 3.1 encoded in reverse traces.
Actual two-meeting uniqueness supplies equality of all later stations,
not merely equality at the two end sites. -/
theorem actual_split_site_mem (ω : Site→ℝ)
    (huni : ∀ a b : Site,a≤b→∃! p : LPP.Path a b,p.IsGeodesic ω)
    (τ : ℤ) (S : Finset (ℕ→ℤ)) (a b n k : ℕ) (hab:a≤b) (hbn:b≤n) (hk:k<b-a)
    (hgeo : ∀ p∈S,IsGeodesicTrace ω τ n p)
    (p q : ℕ→ℤ) (hp:p∈S) (hq:q∈S)
    (hsplit:p (b-k)=q (b-k)) (hterminal:p b=q b)
    (hne:p (b-(k+1))≠q (b-(k+1))) :
    (k,p (b-k))∈splitSites (S.image fun P=>reverseTrace P a b) (b-a) := by
  obtain ⟨x,y,π,hτ,hLen,hπ,Hp⟩ := hgeo p hp
  obtain ⟨z,w,σ,hτ',hLen',hσ,Hq⟩ := hgeo q hq
  have htmeet := synchronized_site_eq π σ (hτ.trans hτ'.symm) (b-k) (by omega) (by omega)
    (by rwa [Hp,Hq] at hsplit)
  have humeet := synchronized_site_eq π σ (hτ.trans hτ'.symm) b (by omega) (by omega)
    (by rwa [Hp,Hq] at hterminal)
  have hagree : ∀ i≤k,p (b-i)=q (b-i) := by
    intro i hi
    rw [Hp,Hq]
    exact congrArg Prod.fst (geodesics_agree_between_meetings ω huni π σ hπ hσ (b-k) b (by omega)
      (by omega) (by omega) htmeet humeet (b-i) (by omega) (by omega))
  have H := shared_suffix_split_mem (S.image fun P=>reverseTrace P a b) (b-a) k hk
    (reverseTrace p a b) (reverseTrace q a b) (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)
    (reverseTrace_take_agree p q a b k hk.le hagree) (reverseTrace_take_differ p q a b k hk hne)
  simpa only [reverseTrace_last p a b k hk.le] using H

theorem actual_split_count_bound (S : Finset (ℕ→ℤ)) (a b : ℕ) :
    (suffixLevels (S.image fun P=>reverseTrace P a b) 0).card+
      (splitSites (S.image fun P=>reverseTrace P a b) (b-a)).card≤
        (S.image fun P=>reverseTrace P a b).card := by
  apply distinct_split_sites_bound
  intro P hP
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  exact reverseTrace_length q a b

#print axioms actual_split_site_mem
#print axioms actual_split_count_bound
end KpzJumpAudit
