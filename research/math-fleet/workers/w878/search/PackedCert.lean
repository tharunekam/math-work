import ClassifierSym

namespace Cage70.Checker

/-- Low-first, 16 bits per preorder token. A reference is an ordinary Cert
and is checked in the caller's concrete adjacency and exclusion state. -/
def decodeCert (witness : Nat → ModelWitness) (refCert : Nat → Cert) :
    Nat → Nat → Cert × Nat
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
    else if 32768 ≤ tok then
      (.model (witness (tok - 32768)), rest)
    else
      let v := tok - 70
      let p := Fin.ofNat 35 (v / 35 % 35)
      let l := Fin.ofNat 35 (v % 35)
      let s := Fin.ofNat 9 (v / 1225)
      let (yes, tail) := decodeCert witness refCert depth rest
      let (no, done_) := decodeCert witness refCert depth tail
      (if s = 0 then .split p l yes no else .symSplit p l s yes no, done_)

def noRef (_ : Nat) : Cert := .deadPoint 0

def defaultWitness : ModelWitness :=
  ⟨0, false, id, id, id, id⟩

def packedMap (word : Nat) (i : Lab) : Lab :=
  Fin.ofNat 35 ((word >>> (6 * i.val)) % 64)

def indexedWitness (t : Fin 3) (flip : Bool) (p ip l il : Nat) : ModelWitness :=
  ⟨t, flip, packedMap p, packedMap ip, packedMap l, packedMap il⟩

end Cage70.Checker
