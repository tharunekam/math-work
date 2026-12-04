"""Emit only the sparse checked interval table. Complete pair witnesses stay in the JSON audit."""
import json
from pathlib import Path
from emit_raw_lean import angle, gold, listing, vec

BASE = Path(__file__).resolve().parent


def chunked_array(items, per_line):
    items = list(items)
    blocks = [','.join(items[i:i+per_line]) for i in range(0, len(items), per_line)]
    return '#[' + ',\n  '.join(blocks) + ']'


def main():
    projection = json.loads((BASE / 'global-projections.json').read_text())
    cache = json.loads((BASE / 'projection-ranges.json').read_text())['rows']
    slots = [[] for _ in range(228)]
    for slot, (obj, _, _, _, _, _) in enumerate(cache):
        slots[obj].append(slot)
    for row in slots:
        assert row and [cache[s][1] for s in row] == sorted({cache[s][1] for s in row})
    sections = ['''import RawData

/-! Sparse exact projection bounds for the 228 solids. Objects 0..56 are
connectors and 57..227 are rods. Each object's list of slots has strictly
increasing axis indices. -/

namespace PerkelCertificate.Data

noncomputable section

structure ProjectionRange where
  object : Nat
  axis : Nat
  low : Golden
  high : Golden
  deriving DecidableEq, Repr''']

    def define(name, ty, body):
        sections.append(f'noncomputable def {name} : {ty} :=\n  {body}')

    define('normals', 'Array GVec', chunked_array((vec([(x,0) for x in n]) for n in projection['normals']), 4))
    define('projectionCache', 'Array ProjectionRange', chunked_array(
        (angle(obj,k,gold(lo),gold(hi)) for obj,k,_,_,lo,hi in cache),4))
    define('slots', 'Array (List Nat)', chunked_array(map(listing, slots), 1))
    sections.append('end\n\nend PerkelCertificate.Data')
    output = BASE.parent / 'ProjectionsData.lean'
    output.write_text('\n\n'.join(sections) + '\n')
    print(output.name, output.stat().st_size, 'bytes; raw+projection bytes',
          (BASE.parent / 'RawData.lean').stat().st_size + output.stat().st_size)


if __name__ == '__main__':
    main()
