/- SPDX-License-Identifier: Apache-2.0
Standing turns and all owner masks for the S(q), q>0, crossing host
construction, with independent lengths at its three repeated phases.
-/
import W19ClockWordPhases
namespace W19CrossHostTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19MaskWord
  W19ClockWordPhases

private def start : List Key := [(.a,.both)]
private def bc : List Key := [(.b,.second),(.c,.second)]
private def joinBC : List Key := [(.b,.second),(.c,.both),(.b,.first)]
private def ab : List Key := [(.a,.first),(.b,.first)]
private def joinAB : List Key := [(.a,.both),(.b,.both)]
private def ac : List Key := [(.c,.first),(.a,.second)]
private def finish : List Key := [(.c,.first),(.a,.both)]

def schedule (n q k : ℕ) := start++(repeatWord bc n++(joinBC++(repeatWord ab q++
      (joinAB++(repeatWord ac k++finish)))))

private def initial : Parity := ⟨true,true,true⟩
private def leadB : Parity := ⟨false,false,true⟩
private def leadC : Parity := ⟨true,false,false⟩
private def finalState : Parity := ⟨false,false,false⟩

private theorem legal (n q k : ℕ) : Turns ⟨0,0,0⟩ (schedule n q k) := by
  apply turns (p:=finalState) _ rfl rfl
  change run initial (schedule n q k)=some finalState
  rw [schedule,append (show run initial start=some leadB from rfl),
    append (repetitions (show run leadB bc=some leadB from rfl) n),
    append (show run leadB joinBC=some initial from rfl),
    append (repetitions (show run initial ab=some initial from rfl) q),
    append (show run initial joinAB=some leadC from rfl),
    append (repetitions (show run leadC ac=some leadC from rfl) k)]
  rfl

private theorem projA (n q k : ℕ) : masks .a (schedule n q k)=.both::(List.replicate q .first++
    .both::(List.replicate k .second++[.both])) := by
  simp only [schedule,masksAppend,repeatEmpty .a bc rfl,repeatOne .a ab .first rfl,
    repeatOne .a ac .second rfl]
  rfl

private theorem projB (n q k : ℕ) : masks .b (schedule n q k)=List.replicate n .second++
    .second::.first::(List.replicate q .first++[.both]) := by
  simp only [schedule,masksAppend,repeatOne .b bc .second rfl,repeatOne .b ab .first rfl,
    repeatEmpty .b ac rfl]
  rfl

private theorem projC (n q k : ℕ) : masks .c (schedule n q k)=List.replicate n .second++
    .both::(List.replicate k .first++[.first]) := by
  simp only [schedule,masksAppend,repeatOne .c bc .second rfl,repeatEmpty .c ab rfl,
    repeatOne .c ac .first rfl]
  rfl

theorem ordered (n q k : ℕ) (x y z : Tree) (sa sb : List HeaderReader)
    (ha : leavesOf x=.both::(List.replicate q .first++ .both::(List.replicate k .second++ .both::sa)))
    (hb : leavesOf y=List.replicate n .second++ .second::.first::(List.replicate q .first++ .both::sb))
    (hc : leavesOf z=List.replicate n .second++ .both::(List.replicate k .first++[.first])) :
    Ordered (initialWorld x y z) (schedule n q k) := by
  apply W19MaskWord.ordered x y z _ sa sb
  · simpa [projA,List.append_assoc] using ha
  · simpa [projB,List.append_assoc] using hb
  · simpa [projC] using hc
  · intro o;cases o <;> simp [projA,projB,projC]
  · exact legal n q k
end W19CrossHostTurns
