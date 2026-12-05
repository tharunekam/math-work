"""Emit a Lean kernel replay of the exact rational Bernstein-control table."""
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DIGEST = '9f862e442344004407c0769f8ecdfe681ca3d3fd926c25eae093fd5e555524dc'
SHIFT = 4096

HEADER = '''prelude
import Init.Prelude

namespace VegaRayControls

/-- Coefficients a,b,c of each endpoint energy have a common offset of 4096.
Subtraction of the corresponding offset target exactly cancels the offset. -/
structure Row where
  piece : Nat
  a : Nat
  b : Nat
  c : Nat
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  left : Nat
  middle : Nat
  right : Nat

def both : Bool → Bool → Bool | true, b => b | false, _ => false

def poly (a b c p q : Nat) : Nat :=
  Nat.add (Nat.mul a (Nat.mul q q))
    (Nat.add (Nat.mul b (Nat.mul p q)) (Nat.mul c (Nat.mul p p)))

def twiceMixed (a b c p q r s : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.mul 2 a) (Nat.mul q s))
    (Nat.add (Nat.mul b (Nat.add (Nat.mul p s) (Nat.mul r q)))
             (Nat.mul (Nat.mul 2 c) (Nat.mul p r)))

def check (x : Row) : Bool :=
  let lo := Nat.beq x.piece 0
  let a := match lo with | true => 4434 | false => 4096
  let b := match lo with | true => 3680 | false => 4356
  let c := match lo with | true => 4424 | false => 4136
  let side := match lo with
    | true => Nat.ble (Nat.mul 18 x.r) (Nat.mul 13 x.s)
    | false => both (Nat.ble (Nat.mul 13 x.q) (Nat.mul 18 x.p)) (Nat.ble x.r x.s)
  let left := Nat.beq (poly x.a x.b x.c x.p x.q) (Nat.add (poly a b c x.p x.q) x.left)
  let mid := Nat.beq (twiceMixed x.a x.b x.c x.p x.q x.r x.s)
    (Nat.add (twiceMixed a b c x.p x.q x.r x.s) x.middle)
  let right := Nat.beq (poly x.a x.b x.c x.r x.s) (Nat.add (poly a b c x.r x.s) x.right)
  both (Nat.ble x.piece 1) (both (Nat.ble 1 x.q) (both (Nat.ble 1 x.s)
    (both (Nat.ble (Nat.mul x.p x.s) (Nat.mul x.r x.q))
    (both side (both left (both mid right))))))

def allRows : List Row → Bool
  | .nil => true
  | .cons x rest => both (check x) (allRows rest)

def allGroups : List (List Row) → Bool
  | .nil => true
  | .cons xs rest => both (allRows xs) (allGroups rest)

def count : List (List Row) → Nat
  | .nil => 0
  | .cons xs rest => Nat.add xs.length (count rest)

'''

def lean_list(expressions):
    return ''.join('List.cons (' + s + ') (\n' for s in expressions) + 'List.nil' + ')' * len(expressions)

def generate():
    raw = (ROOT / 'ray-bernstein-table.txt').read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    rows = []
    for line in raw.decode().splitlines():
        row = list(map(int, line.split()))
        row[1:4] = [v + SHIFT for v in row[1:4]]
        assert len(row) == 11 and min(row) >= 0
        rows.append('Row.mk ' + ' '.join(map(str, row)))
    assert len(rows) == 2594
    chunks = []
    body = [HEADER]
    for start in range(0, len(rows), 32):
        name = 'group' + str(start // 32).zfill(3)
        chunks.append(name)
        body.append('def ' + name + ' : List Row :=\n' + lean_list(rows[start:start + 32]) + '\n')
    body.append('def groups : List (List Row) :=\n' + lean_list(chunks) + '\n')
    body.append('set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\n'
                'theorem all_controls : Eq (allGroups groups) true := rfl\n'
                'theorem row_count : Eq (count groups) 2594 := rfl\nend VegaRayControls\n'
                '#print axioms VegaRayControls.all_controls\n#print axioms VegaRayControls.row_count\n')
    (ROOT / 'RayFiniteControls.lean').write_text('\n'.join(body))

if __name__ == '__main__':
    generate()
