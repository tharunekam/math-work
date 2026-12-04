"""Write only the raw, frozen source data and verified support constants."""
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent


def angle(*items):
    return '⟨' + ','.join(map(str, items)) + '⟩'


def listing(items, sep=','):
    return '[' + sep.join(map(str, items)) + ']'


def array(items, sep=','):
    return '#' + listing(items, sep)


def gold(q):
    return angle(*q)


def vec(v):
    return angle(*map(gold, v))


def plane(row):
    return '(' + vec([row[0:2], row[2:4], row[4:6]]) + ',' + gold(row[6:8]) + ')'


def tuple_nat(xs):
    return '(' + ','.join(map(str, xs)) + ')'


def main():
    world = json.loads((BASE / 'solid-phi4.json').read_text())
    pp = json.loads((BASE / 'planes-phi4.json').read_text())
    names = sorted(world['families'])
    sections = ['''import PolytopeCertificate

/-! Frozen vZome input for the Perkel solid realization. All physical geometric
coordinates and matrix entries are represented at eight times their source
value in the basis (1, φ). Plane constants act on these integer coordinates. -/

namespace PerkelCertificate.Data

noncomputable section

structure GMat where
  r0 : GVec
  r1 : GVec
  r2 : GVec
  deriving DecidableEq, Repr

structure Family where
  orbitPrototype8 : GVec
  unitLength8 : Golden
  meshPrototype8 : GVec
  vertices8 : Array GVec
  faceIndices : Array (List Nat)
  usedIndices : List Nat
  halfScaleVertices : List Nat
  fullScaleVertices : List Nat
  deriving DecidableEq, Repr

structure Rod where
  u : Nat
  v : Nat
  family : Nat
  nativeRotation : Nat
  nativeSense : Int
  nativeFactor8 : Golden
  meshRotation : Nat
  meshReverse : Bool
  socketU : Nat
  socketV : Nat
  deriving DecidableEq, Repr''']

    def define(name, kind, body):
        sections.append(f'noncomputable def {name} : {kind} :=\n  {body}')

    define('familyNames', 'Array String', array(json.dumps(s) for s in names))
    families = []
    for name in names:
        f = world['families'][name]
        families.append(angle(vec(f['orbitPrototype8']), gold(f['unitLength8']), vec(f['meshPrototype8']),
                              array(map(vec, f['vertices8'])), array(map(listing, f['faceIndices'])),
                              listing(f['usedIndices']), listing(f['halfScaleVertices']), listing(f['fullScaleVertices'])))
    define('familyData', 'Array Family', array(families, ',\n  '))
    define('rotations', 'Array GMat', array([angle(*map(vec, m)) for m in world['rotationMatrices8']], ',\n  '))
    define('connector', 'List GVec', listing(map(vec, world['connectorVertices8']), ',\n  '))
    define('connectorFaces', 'Array (List Nat)', array(map(listing, world['connectorFaces']), ',\n  '))
    define('nodeCoords', 'Array GVec', array(map(vec, world['nodeCoordinates8']), ',\n  '))
    define('labels', 'Array (Nat × Nat)', array(map(tuple_nat, world['brouwerNodeLabels']), ',\n  '))
    rods = []
    for r in world['rods']:
        mi, rev = r['meshPose']
        rods.append(angle(r['u'], r['v'], names.index(r['family']), r['nativeRotation'], r['nativeSense'],
                          gold(r['nativeFactor8']), mi, str(bool(rev)).lower(), *r['socketUV']))
    define('rods', 'Array Rod', array(rods, ',\n  '))
    define('worldMeshes', 'Array (List GVec)', array([listing(vec(row[3]) for row in r['worldRows']) for r in world['rods']], ',\n  '))
    define('nodeFacePlanes', 'Array (GVec × Golden)', array(map(plane, pp['nodeFacePlanes']), ',\n  '))
    define('incidentRelativePlanes', 'Array (GVec × Golden)', array(map(plane, pp['incidentRelativePlanes']), ',\n  '))
    define('incidentRows', 'Array (Nat × Nat × Nat × Nat)', array(map(tuple_nat, pp['incidentRows']), ',\n  '))
    tight = ['(' + str(row[0]) + ',' + str(row[1]) + ',' + plane(row[2:])[1:] for row in pp['nonincidentAbsoluteRows']]
    define('nonincidentAbsoluteRows', 'List (Nat × Nat × GVec × Golden)', listing(tight, ',\n  '))
    sections.append('end\n\nend PerkelCertificate.Data')
    output = BASE.parent / 'RawData.lean'
    output.write_text('\n\n'.join(sections) + '\n')
    print(output.name, output.stat().st_size, 'bytes')


if __name__ == '__main__':
    main()
