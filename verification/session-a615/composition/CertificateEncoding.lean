import AllProgramCore
import Mathlib.Tactic.Eval

namespace Cage70.Checker.Composition

/-- This diagnostic encoder covers the negative certificates in mask 4459.
Model tokens deliberately use the default witness; the independent checker
still has to validate every generated certificate. -/
def tokens : Cert → List Nat → List Nat
  | .deadPoint p, tail => p.val :: tail
  | .deadLine l, tail => (35 + l.val) :: tail
  | .model _, tail => 32768 :: tail
  | .split p l yes no, tail =>
      (70 + 35 * p.val + l.val) :: tokens yes (tokens no tail)
  | .symSplit p l sym yes no, tail =>
      (70 + 35 * (35 * sym.val + p.val) + l.val) :: tokens yes (tokens no tail)

def packed (cert : Cert) : Nat :=
  (tokens cert []).foldr (fun tok tail => tok + (tail <<< 16)) 0

def packChunks : List Nat → Nat → Nat → List Nat
  | [], used, word => if used = 0 then [] else [word]
  | tok :: tail, used, word =>
      let word := word + (tok <<< (16 * used))
      if used + 1 = 32 then word :: packChunks tail 0 0
      else packChunks tail (used + 1) word

def chunks (cert : Cert) : List Nat := packChunks (tokens cert []) 0 0

structure TokenStream where
  rest : List Nat
  word : Nat
  remaining : Nat

def TokenStream.take (stream : TokenStream) : Nat × TokenStream :=
  if stream.remaining = 0 then
    match stream.rest with
    | [] => (0, stream)
    | word :: rest => (word % 65536, ⟨rest, word >>> 16, 31⟩)
  else
    (stream.word % 65536,
      ⟨stream.rest, stream.word >>> 16, stream.remaining - 1⟩)

def decodeChunks : Nat → TokenStream → Cert × TokenStream
  | 0, stream => (.deadPoint 0, stream)
  | fuel + 1, stream =>
      let (tok, rest) := stream.take
      if tok < 35 then
        (.deadPoint (Fin.ofNat 35 tok), rest)
      else if tok < 70 then
        (.deadLine (Fin.ofNat 35 (tok - 35)), rest)
      else if 32768 ≤ tok then
        (.model defaultWitness, rest)
      else
        let value := tok - 70
        let p := Fin.ofNat 35 (value / 35 % 35)
        let l := Fin.ofNat 35 (value % 35)
        let sym := value / 1225
        let (yes, tail) := decodeChunks fuel rest
        let (no, done_) := decodeChunks fuel tail
        (if sym = 0 then .split p l yes no
         else .symSplit p l (Fin.ofNat 9 sym) yes no, done_)

def fromChunks (fuel : Nat) (data : List Nat) : Cert :=
  (decodeChunks fuel ⟨data, 0, 0⟩).1

theorem andTrue {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  simp only [ha, hb, Bool.and_self]

#print axioms andTrue

end Cage70.Checker.Composition
