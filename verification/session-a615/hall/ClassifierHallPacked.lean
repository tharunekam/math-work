import ClassifierHall

namespace Cage70.Checker

/-!
Hall packet opcodes are disjoint from the legacy model range.
Raw C++ model token65535 is converted by the packer to45056+index;
49152+index denotes a shared HallCert reference. Only70..11094
are split opcodes. Radius leaves use28500..28569 and Hall leaves
use30000+64*(35*side+root)+subset, at most34479.
Every decoded tree is checked by checkFromHall; malformed input is not trusted.
-/
def decodeHallCert (witness : Nat → ModelWitness) (refCert : Nat → HallCert) :
    Nat → Nat → HallCert × Nat
  | 0, data => (.deadPoint 0, data)
  | depth + 1, data =>
    let tok := data % 65536
    let rest := data >>> 16
    if tok < 35 then
      (.deadPoint (Fin.ofNat 35 tok), rest)
    else if tok < 70 then
      (.deadLine (Fin.ofNat 35 (tok - 35)), rest)
    else if 49152 ≤ tok then
      (refCert (tok - 49152), rest)
    else if 45056 ≤ tok then
      (.model (witness (tok - 45056)), rest)
    else if 30000 ≤ tok ∧ tok < 34480 then
      let v := tok - 30000
      let root := v / 64
      let x := Fin.ofNat 35 (root % 35)
      (if root < 35 then .hallPoint x (v % 64) else .hallLine x (v % 64), rest)
    else if 28500 ≤ tok ∧ tok < 28570 then
      let v := tok - 28500
      (if v < 35 then .radiusPoint (Fin.ofNat 35 v)
        else .radiusLine (Fin.ofNat 35 (v - 35)), rest)
    else if tok < 11095 then
      let v := tok - 70
      let p := Fin.ofNat 35 (v / 35 % 35)
      let l := Fin.ofNat 35 (v % 35)
      let s := Fin.ofNat 9 (v / 1225)
      let (yes, tail) := decodeHallCert witness refCert depth rest
      let (no, done_) := decodeHallCert witness refCert depth tail
      (if s = 0 then .split p l yes no else .symSplit p l s yes no, done_)
    else (.deadPoint 0, rest)

def noHallRef (_ : Nat) : HallCert := .deadPoint 0

theorem decodeHallCert_lastHall (w : Nat → ModelWitness) (r : Nat → HallCert) :
    (decodeHallCert w r 1 34479).1 = .hallLine 34 63 := rfl

theorem decodeHallCert_lastRadius (w : Nat → ModelWitness) (r : Nat → HallCert) :
    (decodeHallCert w r 1 28569).1 = .radiusLine 34 := rfl

theorem decodeHallCert_firstModel (w : Nat → ModelWitness) (r : Nat → HallCert) :
    (decodeHallCert w r 1 45056).1 = .model (w 0) := rfl

theorem decodeHallCert_firstReference (w : Nat → ModelWitness) (r : Nat → HallCert) :
    (decodeHallCert w r 1 49152).1 = r 0 := rfl

end Cage70.Checker
#print axioms Cage70.Checker.decodeHallCert_lastHall
#print axioms Cage70.Checker.decodeHallCert_lastRadius
#print axioms Cage70.Checker.decodeHallCert_firstModel
#print axioms Cage70.Checker.decodeHallCert_firstReference
