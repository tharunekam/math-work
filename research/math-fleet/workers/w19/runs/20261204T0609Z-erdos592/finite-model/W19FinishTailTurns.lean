/- SPDX-License-Identifier: Apache-2.0
Standing turns for a crossing host with an additional BC suffix before C finishes.
-/
import W19ClockWordPhases
namespace W19FinishTailTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19MaskWord
  W19ClockWordPhases

private def start : List Key := [(.a,.both)]
private def bc : List Key := [(.b,.second),(.c,.second)]
private def joinBC : List Key := [(.b,.second),(.c,.both),(.b,.first)]
private def ab : List Key := [(.a,.first),(.b,.first)]
private def joinAB : List Key := [(.a,.both),(.b,.both)]
private def ac : List Key := [(.c,.first),(.a,.second)]
private def finish : List Key := [(.c,.first),(.a,.both)]

private def cb : List Key := [(.c,.second),(.b,.second)]

def schedule (n q k t : ℕ) := start++(repeatWord bc n++(joinBC++(repeatWord ab q++
      (joinAB++(repeatWord ac k++(finish++repeatWord cb t))))))

private def initial : Parity := ⟨true,true,true⟩
private def leadB : Parity := ⟨false,false,true⟩
private def leadC : Parity := ⟨true,false,false⟩
private def finalState : Parity := ⟨false,false,false⟩

private theorem legal (n q k t : ℕ) : Turns ⟨0,0,0⟩ (schedule n q k t) := by
  apply turns (p:=finalState) _ rfl rfl
  change run initial (schedule n q k t)=some finalState
  rw [schedule,append (show run initial start=some leadB from rfl),
    append (repetitions (show run leadB bc=some leadB from rfl) n),
    append (show run leadB joinBC=some initial from rfl),
    append (repetitions (show run initial ab=some initial from rfl) q),
    append (show run initial joinAB=some leadC from rfl),
    append (repetitions (show run leadC ac=some leadC from rfl) k),
    append (show run leadC finish=some finalState from rfl)]
  exact repetitions (show run finalState cb=some finalState from rfl) t


def aMasks (q k : ℕ) : List HeaderReader := .both::(List.replicate q .first++ .both::(List.replicate k .second++[.both]))
def bMasks (n q t : ℕ) : List HeaderReader := List.replicate n .second++ .second::.first::(List.replicate q .first++ .both::List.replicate t .second)
def cMasks (n k t : ℕ) : List HeaderReader := List.replicate n .second++ .both::(List.replicate k .first++ .first::List.replicate t .second)

private theorem projections (n q k t : ℕ) :
    masks .a (schedule n q k t)=aMasks q k ∧ masks .b (schedule n q k t)=bMasks n q t ∧
    masks .c (schedule n q k t)=cMasks n k t := by
  refine ⟨?_,?_,?_⟩
  · simp only [schedule,masksAppend,repeatEmpty .a bc rfl,repeatOne .a ab .first rfl,repeatOne .a ac .second rfl,repeatEmpty .a cb rfl];rfl
  · simp only [schedule,masksAppend,repeatOne .b bc .second rfl,repeatOne .b ab .first rfl,repeatEmpty .b ac rfl,repeatOne .b cb .second rfl];rfl
  · simp only [schedule,masksAppend,repeatOne .c bc .second rfl,repeatEmpty .c ab rfl,repeatOne .c ac .first rfl,repeatOne .c cb .second rfl];rfl

theorem ordered (n q k t : ℕ) (x y z : Tree) (sa sb : List HeaderReader)
    (ha : leavesOf x=aMasks q k++sa) (hb : leavesOf y=bMasks n q t++sb)
    (hc : leavesOf z=cMasks n k t) : Ordered (initialWorld x y z) (schedule n q k t) := by
  obtain ⟨a,b,c⟩ := projections n q k t
  apply W19MaskWord.ordered x y z _ sa sb
  · simpa [a] using ha
  · simpa [b] using hb
  · simpa [c] using hc
  · intro o;cases o <;> simp [a,b,c,aMasks,bMasks,cMasks]
  · exact legal n q k t
end W19FinishTailTurns
