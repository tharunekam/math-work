import CertificateEncoding

namespace Cage70.Checker.Composition

/-- Thirty-five six-bit labels exactly fit in 210 bits. -/
def packPermutation (f : Lab → Lab) : Nat :=
  (List.finRange 35).foldr (fun i rest => (f i).val + (rest <<< 6)) 0

/-- A model tag, orientation and all four permutation tables. -/
def packModel (w : ModelWitness) : Nat :=
  w.model.val + (if w.flip then 4 else 0) +
  (packPermutation w.p <<< 3) + (packPermutation w.invP <<< 213) +
  (packPermutation w.l <<< 423) + (packPermutation w.invL <<< 633)

def unpackModel (word : Nat) : ModelWitness :=
  indexedWitness (Fin.ofNat 3 (word % 4)) (word.testBit 2)
    (word >>> 3) (word >>> 213) (word >>> 423) (word >>> 633)

/-- Model words are stored in the same preorder as their marker tokens. -/
def modelWords : Cert → List Nat → List Nat
  | .deadPoint _, tail => tail
  | .deadLine _, tail => tail
  | .model w, tail => packModel w :: tail
  | .split _ _ yes no, tail => modelWords yes (modelWords no tail)
  | .symSplit _ _ _ yes no, tail => modelWords yes (modelWords no tail)

/-- Plain numeric data only. Every decoded value still faces the full checker. -/
def mixedData (cert : Cert) : List Nat × List Nat :=
  (chunks cert, modelWords cert [])

def decodeMixed : Nat → TokenStream → List Nat → Cert × TokenStream × List Nat
  | 0, stream, models => (.deadPoint 0, stream, models)
  | depth + 1, stream, models =>
      let (tok, rest) := stream.take
      if tok < 35 then
        (.deadPoint (Fin.ofNat 35 tok), rest, models)
      else if tok < 70 then
        (.deadLine (Fin.ofNat 35 (tok - 35)), rest, models)
      else if 32768 ≤ tok then
        match models with
        | [] => (.model defaultWitness, rest, [])
        | word :: tail => (.model (unpackModel word), rest, tail)
      else
        let value := tok - 70
        let p := Fin.ofNat 35 (value / 35 % 35)
        let l := Fin.ofNat 35 (value % 35)
        let sym := value / 1225
        let (yes, tail, afterYes) := decodeMixed depth rest models
        let (no, done_, afterNo) := decodeMixed depth tail afterYes
        (if sym = 0 then .split p l yes no
         else .symSplit p l (Fin.ofNat 9 sym) yes no, done_, afterNo)

def fromMixedData (fuel : Nat) (data : List Nat × List Nat) : Cert :=
  (decodeMixed fuel ⟨data.1, 0, 0⟩ data.2).1

end Cage70.Checker.Composition
