"""Bind a checked literal board pilot to the compressed tree and canonical geometric rows."""
import argparse
import json
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('node')
    parser.add_argument('pilot_receipt', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    data = json.loads((HERE / 'manifest.json').read_bytes())
    case = next(row for row in data['cases'] if row['node'] == args.node)
    receipt = json.loads(args.pilot_receipt.read_bytes())
    assert receipt['exit_code'] == 0 and receipt['clauses'] == case['shared_core_clauses']
    assert receipt['core_sha256'] == case['shared_core_sha256']
    assert receipt['tree_sha256'] == case['tree_sha256']
    tapes = (HERE / 'LeafTapes.lean').read_bytes()
    assert sha256(tapes).hexdigest() == data['tapes_lean_sha256']
    node = args.node
    packed = '\n'.join(line for line in tapes.decode().splitlines()
                       if line.startswith(f'private def {node}p') or line.startswith(f'def {node} :'))
    assert f'def {node} : Tape' in packed
    first, second = [(True, True), (True, False), (False, True), (False, False)][case['canonical_case']-1]
    cube = '[' + ','.join(f'({abs(x)-1},{str(x>0).lower()})' for x in case['prefix_units']) + ']'
    geometry = f'{str(first).lower()} {str(second).lower()}'
    formula = f'W40Grouped.formula {geometry} {case["group"]} cube'
    size = 16
    count = receipt['clauses']
    windows = []
    for start in range(0,count,size):
        windows.append(f'private theorem window{start} : (lhs.drop {start}).take {size} = (rhs.drop {start}).take {size} := by decide +kernel')
    end = ((count+size-1)//size)*size
    windows.append(f'private theorem doneRows : lhs.drop {end} = rhs.drop {end} := by decide +kernel')
    proof = 'doneRows'
    for start in reversed(range(0,count,size)):
        proof = f'W40Grouped.eq_drop_of_chunk lhs rhs {start} {size} window{start} ({proof})'
    script = f"""import Pilot
import GroupClause
import DecodeTree

namespace W40Grouped_{node}
open W40PackedBoard W40Numerals W40Coloring W40Rules W40Bridge

{packed}
def cube : List Lit := {cube}

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
private abbrev lhs := {formula}
private abbrev rhs := W40StagedBoardCase.formula

{chr(10).join(windows)}

theorem rows : {formula} = W40StagedBoardCase.formula :=
  {proof}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : certificateCheck {node} {case["fuel"]} ({formula}) {receipt["rounds"]} = true := by
  rw [rows]
  exact W40StagedBoardCase.accepted

theorem outcome {{h : Coloring}} (hp : Packet h) (units : UnitsHold h (W40Cases.unitsFor {geometry}))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2) : Outcome h :=
  W40Grouped.outcome_of_refuted hp units path (certificateCheck_sound checked)

end W40Grouped_{node}
#print axioms W40Grouped_{node}.rows
#print axioms W40Grouped_{node}.checked
#print axioms W40Grouped_{node}.outcome
"""
    args.output.write_text(script)


if __name__ == '__main__':
    main()
