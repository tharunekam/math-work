import AllProgramCore
import Mathlib.Tactic.Eval

/-!
Each node carries a 16-bit opcode and a 16-bit left-subtree count.
The certificate has 22,633 nodes, hence every count fits the header.
The producer quotes only a natural number. The independent checkFrom
theorem evaluates the decoded tree against the original checker.
-/
namespace Cage70.Checker.Sized4396

private def join (tok : Nat) (yes no : Nat × Nat) : Nat × Nat :=
  let count := 1 + yes.1 + no.1
  let header := tok + (yes.1 <<< 16)
  (count, header ||| (yes.2 <<< 32) ||| (no.2 <<< (32 * (1 + yes.1))))

def encode : Cert → Nat × Nat
  | .deadPoint x => (1, x.val)
  | .deadLine x => (1, 35 + x.val)
  | .model _ => (1, 65535)
  | .split p l y n => join (70 + 35 * p.val + l.val) (encode y) (encode n)
  | .symSplit p l s y n =>
      join (70 + 35 * (35 * s.val + p.val) + l.val) (encode y) (encode n)

def decode : Nat → Nat → Cert
  | 0, _ => .deadPoint 0
  | fuel + 1, data =>
    let tok := data % 65536
    if tok < 35 then .deadPoint (Fin.ofNat 35 tok)
    else if tok < 70 then .deadLine (Fin.ofNat 35 (tok - 35))
    else if tok = 65535 then .model defaultWitness
    else
      let v := tok - 70
      let p := Fin.ofNat 35 (v / 35 % 35)
      let l := Fin.ofNat 35 (v % 35)
      let sym := v / 1225
      let leftBits := 32 * ((data >>> 16) % 65536)
      let yes := decode fuel ((data >>> 32) &&& ((1 <<< leftBits) - 1))
      let no := decode fuel (data >>> (32 + leftBits))
      if sym = 0 then .split p l yes no
      else .symSplit p l (Fin.ofNat 9 sym) yes no

end Cage70.Checker.Sized4396
