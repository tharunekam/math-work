/- SPDX-License-Identifier: Apache-2.0
Actual physical standing turns for every interior mirrored U(p) host.
The two full Boolean orientations at all three seats are checked directly.
-/
import W19ClockWordPhases
namespace W19ReverseCrossHostTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19MaskWord W19ClockWordPhases

private def ab : List Key := [(.a,.first),(.b,.first)]
private def beginAC : List Key := [(.a,.both),(.b,.both),(.c,.first)]
private def ac : List Key := [(.a,.second),(.c,.first)]
private def joinAC : List Key := [(.a,.both),(.c,.both)]
private def ba : List Key := [(.b,.first),(.a,.first)]
private def closeA : List Key := [(.b,.first),(.a,.both)]
private def bc : List Key := [(.b,.second),(.c,.second)]
private def lastB : List Key := [(.b,.second)]

def schedule (p k s n : ℕ) := repeatWord ab p ++ (beginAC ++ (repeatWord ac k ++ (joinAC ++
    (repeatWord ba s ++ (closeA ++ (repeatWord bc n ++ lastB))))))

private def entry : Parity := ⟨true,true,true⟩
private def aOnly : Parity := ⟨true,true,false⟩
private def bFirst : Parity := ⟨false,true,true⟩
private def bSecond : Parity := ⟨false,false,true⟩
private def terminal : Parity := ⟨false,false,false⟩

private theorem legal (p k s n : ℕ) : Turns ⟨0,0,0⟩ (schedule p k s n) := by
  apply turns (p:=terminal) _ rfl rfl
  change run entry (schedule p k s n)=some terminal
  rw [schedule,append (repetitions (show run entry ab=some entry from rfl) p),
    append (show run entry beginAC=some aOnly from rfl),
    append (repetitions (show run aOnly ac=some aOnly from rfl) k),
    append (show run aOnly joinAC=some bFirst from rfl),
    append (repetitions (show run bFirst ba=some bFirst from rfl) s),
    append (show run bFirst closeA=some bSecond from rfl),
    append (repetitions (show run bSecond bc=some bSecond from rfl) n)]
  rfl

private theorem projA (p k s n : ℕ) : masks .a (schedule p k s n)=
    List.replicate p .first ++ .both::(List.replicate k .second++ .both::(List.replicate s .first++[.both])) := by
  simp only [schedule,masksAppend,repeatOne .a ab .first rfl,repeatOne .a ac .second rfl,
    repeatOne .a ba .first rfl,repeatEmpty .a bc rfl]
  rfl

private theorem projB (p k s n : ℕ) : masks .b (schedule p k s n)=
    List.replicate p .first ++ .both::(List.replicate s .first++ .first::(List.replicate n .second++[.second])) := by
  simp only [schedule,masksAppend,repeatOne .b ab .first rfl,repeatEmpty .b ac rfl,
    repeatOne .b ba .first rfl,repeatOne .b bc .second rfl]
  rfl

private theorem projC (p k s n : ℕ) : masks .c (schedule p k s n)=
    .first::(List.replicate k .first++ .both::List.replicate n .second) := by
  simp only [schedule,masksAppend,repeatEmpty .c ab rfl,repeatOne .c ac .first rfl,
    repeatEmpty .c ba rfl,repeatOne .c bc .second rfl]
  change HeaderReader.first :: (_ ++ HeaderReader.both :: (List.replicate n .second ++ [])) = _
  rw [List.append_nil]

theorem ordered (p k s n : ℕ) (x y z : Tree)
    (ha : leavesOf x=List.replicate p .first ++ .both::(List.replicate k .second++ .both::(List.replicate s .first++[.both])))
    (hb : leavesOf y=List.replicate p .first ++ .both::(List.replicate s .first++ .first::(List.replicate n .second++[.second])))
    (hc : leavesOf z=.first::(List.replicate k .first++ .both::List.replicate n .second)) :
    Ordered (initialWorld x y z) (schedule p k s n) := by
  apply W19MaskWord.ordered x y z _ [] []
  · simpa [projA] using ha
  · simpa [projB] using hb
  · simpa [projC] using hc
  · intro o; cases o <;> simp [projA,projB,projC]
  · exact legal p k s n
end W19ReverseCrossHostTurns
