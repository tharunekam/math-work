import OddClosedSites
import SixColourWords

namespace Erdos132.CyclicSmallWords
open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_pos → chordNormSq_pos
open Erdos132.CircleChordProgressions (consecutive segment full_period)

def hue {n : Nat} (word : String) (a b : Fin n) : Nat :=
  let i := min a.val b.val
  let j := max a.val b.val
  let k := i*(2*n-1-i)/2+j-i-1
  ((word.toList[k]?).getD '0').toNat-'0'.toNat

def word11 := "012032415431022314534443300522304135214031512142501245102530503554"
def rim11 (i : Nat) : Fin 12 :=
  ([0,1,3,5,10,8,2,7,11,6,4] : List (Fin 12))[i%11]?.getD 0

set_option maxRecDepth 100000 in
theorem catalogue11 : Erdos132.SixColourFacets.words12[14]?=some word11 := by decide

def word13 := "001232451435103242154535453430221544303212350141020541120125031520132304340554"
def rim13 (i : Nat) : Fin 13 :=
  ([0,1,3,8,11,4,7,10,6,5,12,9,2] : List (Fin 13))[i%13]?.getD 0

set_option maxRecDepth 100000 in
theorem catalogue13 : Erdos132.SixColourFacets.words13[2]?=some word13 := by decide

set_option maxRecDepth 100000 in
theorem eleven_covers : ∀ a : Fin 12, a=9 ∨ ∃ j : Fin 11, rim11 j.val=a := by decide

set_option maxRecDepth 100000 in
theorem thirteen_covers : ∀ a : Fin 13, ∃ j : Fin 13, rim13 j.val=a := by decide

set_option maxRecDepth 100000 in
private theorem rim11_data : ∀ i : Fin 12,
    rim11 i.val≠9 ∧ hue word11 (rim11 i.val) 9=5 ∧
    rim11 i.val≠rim11 (i.val+1) ∧ hue word11 (rim11 i.val) (rim11 (i.val+1))=0 ∧
    rim11 (i.val+2)≠rim11 (i.val+1) ∧ hue word11 (rim11 (i.val+2)) (rim11 (i.val+1))=0 ∧
    rim11 i.val≠rim11 (i.val+2) := by decide

set_option maxRecDepth 100000 in
private theorem no_early_return : ∀ i : Fin 11, 0<i.val → rim11 i.val≠rim11 0 := by decide

/-- Word 14 on twelve sites consists of an eleven-point rotation orbit
and its actual center, here vertex 9. -/
theorem centered_eleven (site : Fin 12 → ℂ) (inj : Function.Injective site) (value : Nat → ℝ)
    (measured : ∀ a b, a≠b → chordNormSq (site a-site b)=value (hue word11 a b)) :
    ∃ W q : ℂ, W≠0 ∧ q^11=1 ∧ (∀ i, 0<i → i<11 → q^i≠1) ∧
      ∀ i, i≤11 → site (rim11 i)=site 9+W*q^i := by
  let z (i : Nat) := site (rim11 i)-site 9
  have nonzero (i : Nat) (bound : i≤11) : z i≠0 :=
    sub_ne_zero.mpr (inj.ne (rim11_data ⟨i,by omega⟩).1)
  have radius (i : Nat) (bound : i≤11) : chordNormSq (z i)=value 5 := by
    obtain ⟨h,e,_⟩ := rim11_data ⟨i,by omega⟩
    exact (measured _ _ h).trans (congrArg value e)
  have triple (i : Nat) (bound : i+2≤11) : z i*z (i+2)=(z (i+1))^2 := by
    obtain ⟨_,_,adj,a,adj',b,apart⟩ := rim11_data ⟨i,by omega⟩
    have ends : z i≠z (i+2) := by
      intro e
      apply apart
      apply inj
      dsimp [z] at e
      linear_combination e
    have chord (j k : Nat) : z j-z k=site (rim11 j)-site (rim11 k) := by dsimp [z]; ring
    apply consecutive (nonzero _ (by omega)) ends
      ((radius i (by omega)).trans (radius (i+1) (by omega)).symm)
      ((radius (i+2) bound).trans (radius (i+1) (by omega)).symm)
    rw [chord,chord]
    exact (measured _ _ adj).trans ((congrArg value a).trans
      (((measured _ _ adj').trans (congrArg value b)).symm))
  have shape := segment z 11 nonzero triple
  have separate (i : Nat) (hpos : 0<i) (bound : i<11) : z i≠z 0 := by
    intro e
    apply no_early_return ⟨i,bound⟩ hpos
    apply inj
    dsimp [z] at e
    linear_combination e
  have period := full_period (by decide : 0<11) _ (nonzero 0 (by decide)) shape (by rfl) separate
  refine ⟨z 0,z 1/z 0,nonzero 0 (by decide),period.1,period.2,?_⟩
  intro i hi
  have e := shape i hi
  change site (rim11 i)-site 9=_ at e
  linear_combination e

set_option maxRecDepth 100000 in
private theorem rim13_data : ∀ i : Fin 13,
    (rim13 (i.val+1)≠rim13 i.val ∧ hue word13 (rim13 (i.val+1)) (rim13 i.val)=0) ∧
    (rim13 (i.val+2)≠rim13 i.val ∧ hue word13 (rim13 (i.val+2)) (rim13 i.val)=1) ∧
    (rim13 (i.val+3)≠rim13 i.val ∧ hue word13 (rim13 (i.val+3)) (rim13 i.val)=5) := by decide

/-- The uniform thirteen-site word is a full thirteenth-root orbit. -/
theorem regular_thirteen (site : Fin 13 → ℂ) (inj : Function.Injective site) (value : Nat → ℝ)
    (measured : ∀ a b, a≠b → chordNormSq (site a-site b)=value (hue word13 a b)) :
    ∃ C W q : ℂ, W≠0 ∧ q^13=1 ∧ q≠1 ∧ ∀ i, i≤13 → site (rim13 i)=C+W*q^i := by
  apply Erdos132.OddClosedWalk.from_positions (fun i => site (rim13 i)) (t:=6) (by decide)
    (L:=value 0) (H:=value 1) (J:=value 5) (inj.ne (by decide)) (by rfl)
  · intro i hi
    obtain ⟨h,e⟩ := (rim13_data ⟨i,by omega⟩).1
    exact (measured _ _ h).trans (congrArg value e)
  · intro i hi
    obtain ⟨h,e⟩ := (rim13_data ⟨i,by omega⟩).2.1
    exact (measured _ _ h).trans (congrArg value e)
  · intro i hi
    obtain ⟨h,e⟩ := (rim13_data ⟨i,by omega⟩).2.2
    exact (measured _ _ h).trans (congrArg value e)

end Erdos132.CyclicSmallWords
#print axioms Erdos132.CyclicSmallWords.eleven_covers
#print axioms Erdos132.CyclicSmallWords.thirteen_covers
#print axioms Erdos132.CyclicSmallWords.catalogue11
#print axioms Erdos132.CyclicSmallWords.catalogue13
#print axioms Erdos132.CyclicSmallWords.centered_eleven
#print axioms Erdos132.CyclicSmallWords.regular_thirteen
