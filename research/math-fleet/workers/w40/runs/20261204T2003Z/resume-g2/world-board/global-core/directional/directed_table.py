"""Pack per-visit destination masks in the order read by the full 8,779-row geometry table."""
import argparse
import json
import lzma
from pathlib import Path

def table(directions):
    src=['import Directed','namespace W40DirectionTable','open W40PackedBoard W40Joint W40SharedWorlds']
    for k,w in enumerate(directions):
        words=[sum(m<<(4*t) for t,m in enumerate(w[j:j+64])) for j in range(0,len(w),64)]
        assert all((words[j//64]>>(4*(j%64)))%16==m for j,m in enumerate(w))
        src.append(f'private def w{k} : Array Nat := #['+','.join(map(hex,words))+']')
    src += ['def words : Array (Array Nat) := #['+','.join(f'w{i}' for i in range(len(directions)))+']',
            '''
def masks (wave : Nat) := (words[wave]?).getD #[]
def lookup (tape : Array Nat) (j : Nat) :=
  (((tape[j/64]?).getD 0) >>> (4*(j%64))) % 16

def run (mask : Nat) (board : Board) : List Nat → Board
  | [] => board
  | w::ws =>
    let ids := numbers ((waveMasks[w]?).getD #[])
    run mask (W40Directed.sweep ids read (lookup (masks w)) mask 0 board) ws

theorem run_good {v : Nat → Bool} (modeled : ∀ j, modelsClause v (read j)) (mask : Nat)
    (ws : List Nat) (r : Nat) (b : Board) (hg : Good v r b) : Good v r (run mask b ws) := by
  induction ws generalizing b with
  | nil => exact hg
  | cons w ws ih => exact ih _ (W40Directed.sweep_good _ read _ 0 b hg modeled)

def check (regions : List Region) :=
  let width := W40SharedWorlds.size regions
  let m := (1 <<< width)-1
  let b := populate regions 0 ⟨width,.empty⟩
  (conflicts (run m b (List.range waveMasks.size)) 1040 &&& m) == m

end W40DirectionTable
#print axioms W40DirectionTable.run_good''']
    return '\n'.join(src)+'\n'

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
    a.output.write_text(table(json.loads(lzma.decompress(a.input.read_bytes()))))
