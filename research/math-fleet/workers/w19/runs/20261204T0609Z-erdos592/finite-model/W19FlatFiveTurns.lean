/- SPDX-License-Identifier: Apache-2.0
Standing turns and exact owner masks for the five-phase flat-right
construction with five independent loop lengths.
-/
import W19ClockWordPhases
namespace W19FlatFiveTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19MaskWord
  W19ClockWordPhases

private def start : List Key := [(.a,.both)]
private def bc : List Key := [(.b,.second),(.c,.second)]
private def joinBC : List Key := [(.b,.second),(.c,.both),(.b,.first)]
private def ab : List Key := [(.a,.first),(.b,.first)]
private def joinAB : List Key := [(.a,.both),(.b,.both)]
private def ac : List Key := [(.c,.first),(.a,.second)]
private def finish : List Key := [(.c,.first),(.a,.both)]

private def handoff : List Key := [(.c,.both),(.b,.first)]
def schedule (t p q r s : ℕ) := start++(repeatWord bc t++(joinBC++(repeatWord ab p++
      (joinAB++(repeatWord ac q++(finish++(handoff++(repeatWord ab r++
      (joinAB++(repeatWord ac s++finish))))))))))

private def initial : Parity := ⟨true,true,true⟩
private def leadB : Parity := ⟨false,false,true⟩
private def leadC : Parity := ⟨true,false,false⟩
private def finalState : Parity := ⟨false,false,false⟩

theorem legal (t p q r s : ℕ) : Turns ⟨0,0,0⟩ (schedule t p q r s) := by
  apply turns (p:=finalState) _ rfl rfl
  change run initial (schedule t p q r s)=some finalState
  rw [schedule,append (show run initial start=some leadB from rfl),
    append (repetitions (show run leadB bc=some leadB from rfl) t),
    append (show run leadB joinBC=some initial from rfl),
    append (repetitions (show run initial ab=some initial from rfl) p),
    append (show run initial joinAB=some leadC from rfl),
    append (repetitions (show run leadC ac=some leadC from rfl) q),
    append (show run leadC finish=some finalState from rfl),
    append (show run finalState handoff=some initial from rfl),
    append (repetitions (show run initial ab=some initial from rfl) r),
    append (show run initial joinAB=some leadC from rfl),
    append (repetitions (show run leadC ac=some leadC from rfl) s)]
  rfl

def aMasks (p q r s : ℕ) : List HeaderReader := .both::(List.replicate p .first++
 .both::(List.replicate q .second++ .both::(List.replicate r .first++ .both::(List.replicate s .second++[.both]))))

def bMasks (t p r : ℕ) : List HeaderReader := List.replicate t .second++
 .second::.first::(List.replicate p .first++ .both::.first::(List.replicate r .first++[.both]))

def cMasks (t q s : ℕ) : List HeaderReader := List.replicate t .second++
 .both::(List.replicate q .first++ .first::.both::(List.replicate s .first++[.first]))

private theorem projections (t p q r s : ℕ) :
    masks .a (schedule t p q r s)=aMasks p q r s ∧ masks .b (schedule t p q r s)=bMasks t p r ∧
    masks .c (schedule t p q r s)=cMasks t q s := by
  refine ⟨?_,?_,?_⟩
  · simp only [schedule,masksAppend,repeatEmpty .a bc rfl,repeatOne .a ab .first rfl,repeatOne .a ac .second rfl];rfl
  · simp only [schedule,masksAppend,repeatOne .b bc .second rfl,repeatOne .b ab .first rfl,repeatEmpty .b ac rfl];rfl
  · simp only [schedule,masksAppend,repeatOne .c bc .second rfl,repeatEmpty .c ab rfl,repeatOne .c ac .first rfl];rfl

theorem ordered (t p q r s : ℕ) (x y z : Tree) (sa sb : List HeaderReader)
    (ha : leavesOf x=aMasks p q r s++sa) (hb : leavesOf y=bMasks t p r++sb)
    (hc : leavesOf z=cMasks t q s) : Ordered (initialWorld x y z) (schedule t p q r s) := by
  obtain ⟨a,b,c⟩ := projections t p q r s
  apply W19MaskWord.ordered x y z _ sa sb
  · simpa [a] using ha
  · simpa [b] using hb
  · simpa [c] using hc
  · intro o;cases o <;> simp [a,b,c,aMasks,bMasks,cMasks]
  · exact legal t p q r s
end W19FlatFiveTurns
