"""Exactly verify the two positive-dependence certificates from published traces."""
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from replay import Board


def component_count(board, vertices):
    unseen = set(vertices)
    count = 0
    while unseen:
        stack = [unseen.pop()]
        while stack:
            new = unseen.intersection(board.neighbors[stack.pop()])
            unseen.difference_update(new)
            stack.extend(new)
        count += 1
    return count


def features(board, own, enemy, losses):
    components = lambda x: component_count(board, x)
    return [len(own), len(enemy), len(losses)+1, components(own),
                     components(enemy), components(board.points-own),
                     components(board.points-enemy), components(board.points-own-enemy)]


def traces(files):
    for path in files:
        data = json.loads(path.read_text())
        if not isinstance(data, dict) or 'prefix_from_empty' not in data:
            continue
        board = Board(*data['board'])
        own, enemy, losses = frozenset(), frozenset(), frozenset()
        vectors = [features(board, own, enemy, losses)]
        for mask in data['prefix_from_empty'] + [r['mask'] for r in data['turns']]:
            placed = frozenset((x, y) for x,y in board.points if mask >> (x+board.width*y) & 1)
            assert not placed & (own|enemy)
            holes = board.points-own-enemy-placed
            losses = board.bounded(enemy, holes)
            assert not board.bounded(own|placed, holes|losses)
            own, enemy = enemy-losses, own|placed
            vectors.append(features(board, own, enemy, losses))
        yield path.name, data['board'], vectors


def determinant(rows):
    """Fraction-based Gaussian elimination on a small integer matrix."""
    a = [list(map(Fraction, row)) for row in rows]
    product = Fraction(1)
    for j in range(len(a)):
        pivot = next((k for k in range(j, len(a)) if a[k][j]), None)
        if pivot is None:
            return 0
        if j != pivot:
            a[j], a[pivot] = a[pivot], a[j]
            product = -product
        product *= a[j][j]
        for k in range(j+1, len(a)):
            factor = a[k][j]/a[j][j]
            a[k] = [x-factor*y for x,y in zip(a[k], a[j])]
    return product


def verify(windows, weights, step, expected_det):
    source = {f:vectors for f,_,vectors in traces([ROOT/name for name,_ in windows])}
    rows = []
    for name, turns in windows:
        history = source[name]
        for turn in turns:
            first, last = history[turn-1], history[turn+step-1]
            rows.append([y-x for x,y in zip(first,last)])
    assert len(rows) == len(weights) == 9 and all(k>0 for k in weights)
    totals = [sum(w*x for w,x in zip(weights,col)) for col in zip(*rows)]
    assert totals == [0]*8 and determinant(rows[:8]) == expected_det
    print(f"{step}-turn certificate: {len(rows)} moves/windows, determinant {expected_det}, totals {totals}")


if __name__=='__main__':
    verify([
        ('capturing-deficit-three-5x5.json', [10,20,27,28,32,35]),
        ('leading-shortfall-5x5.json', [12,26]),
        ('opposite-shortfalls-5x5-h7.json', [16]),
    ], [79,52,39,90,186,210,24,473,28], 1, -28)
    verify([
        ('peak-drop-6x5.json', [22,27,29,30,31]),
        ('capturing-deficit-three-6x5.json', [30,32,33,38]),
    ], [1,11,5,6,1,1,9,16,9], 2, -45)
