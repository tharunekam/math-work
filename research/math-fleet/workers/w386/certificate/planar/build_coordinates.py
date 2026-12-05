"""Build the exact-coordinate realization of 48 fifteen-point orientations."""
from itertools import combinations
from pathlib import Path
import json

here = Path(__file__).resolve().parent
rows = json.loads((here / 'points.json').read_bytes())
order = [rows[f'{case}-{deleted}'] for case in range(1, 4) for deleted in range(16)]
assert len(rows) == len(order) == 48
for row in order:
    xx, yy = row['x'], row['y']
    assert len(xx) == len(yy) == 15 and all(a < b for a, b in zip(xx, xx[1:]))
    areas = [(xx[b]-xx[a])*(yy[c]-yy[a])-(xx[c]-xx[a])*(yy[b]-yy[a])
             for a, b, c in combinations(range(15), 3)]
    assert min(map(abs, areas)) == row['min_area'] > 0

def lookup(entries, variable, start=0):
    if all(value == entries[0] for value in entries):
        return entries[0]
    mid = len(entries) // 2
    left = lookup(entries[:mid], variable, start)
    right = lookup(entries[mid:], variable, start + mid)
    return f'(if {variable} < {start + mid} then {left} else {right})'

data = ['import PlanarBits', 'namespace W386Planar', '']
for axis in ('x','y'):
    tables = []
    ids = []
    for row in order:
        vector = row[axis]
        if vector not in tables:
            tables.append(vector)
        ids.append(tables.index(vector))
    for n, vector in enumerate(tables):
        table = lookup([str(k) for k in vector], 'a.val')
        data += [f'private def {axis}Table{n} (a : Point) : Int :=', '  ' + table, '']
    data += [f'/-- The {axis}-coordinate in the indexed realization. -/',
             f'def {axis} (i : Model) (a : Point) : Int :=',
             '  ' + lookup([f'{axis}Table{n} a' for n in ids], 'i.val'), '']
data += ['''/-- Signed doubled area of the ordered triangle. -/
def area (i : Model) (a b c : Point) : Int :=
  (x i b - x i a) * (y i c - y i a) -
  (x i c - x i a) * (y i b - y i a)

def CoordinateSigns (i : Model) : Prop :=
  ∀ a b : Point, a < b → ∀ c : Point, b < c →
    area i a b c ≠ 0 ∧ model i a b c = decide (0 < area i a b c)

end W386Planar''']
(here / 'PlanarCoordinatesData.lean').write_text('\n'.join(data)+'\n')
for group in range(24):
    lines=['import PlanarCoordinatesData','namespace W386Planar','']
    for i in range(2*group,2*group+2):
        lines += [f'theorem coordinateX{i} : ∀ a b : Point, a < b → x {i} a < x {i} b := by decide +kernel','',f'theorem coordinateSigns{i} : CoordinateSigns {i} := by',
                  '  unfold CoordinateSigns', '  decide +kernel','']
    lines+=['end W386Planar']
    (here / f'PlanarCoordinatesRows{group}.lean').write_text('\n'.join(lines)+'\n')
assembly=[f'import PlanarCoordinatesRows{g}' for g in range(24)] + ['namespace W386Planar','',
'''theorem x_strict (i : Model) {a b : Point} (hab : a < b) : x i a < x i b := by
  match i with''']
assembly.extend(f'  | ⟨{i}, _⟩ => exact coordinateX{i} a b hab' for i in range(48))
assembly += ['''  | ⟨n+48,h⟩ => omega

theorem coordinateSigns (i : Model) : CoordinateSigns i := by
  match i with''']
assembly.extend(f'  | ⟨{i}, _⟩ => exact coordinateSigns{i}' for i in range(48))
assembly += ['''  | ⟨n+48,h⟩ => omega

theorem area_ne_zero (i : Model) {a b c : Point} (hab : a < b) (hbc : b < c) :
    area i a b c ≠ 0 :=
  (coordinateSigns i a b hab c hbc).1

theorem model_eq_orientation (i : Model) {a b c : Point} (hab : a < b) (hbc : b < c) :
    model i a b c = decide (0 < area i a b c) :=
  (coordinateSigns i a b hab c hbc).2

end W386Planar''']
(here / 'PlanarCoordinates.lean').write_text('\n'.join(assembly)+'\n')
