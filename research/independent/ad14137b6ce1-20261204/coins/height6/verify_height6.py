"""Replay selected exact integer gates and the complete height-six room budget.

This certifies finite arithmetic in a paper proof, not the registered Lean root.
The core combinatorics was separately audited in algebra/HEIGHT6_CORE_AUDIT.md.
"""
from pathlib import Path
from fractions import Fraction as F
import hashlib
import json
import time
import search_height6 as core

HERE = Path(__file__).resolve().parent


def choose_rows():
    tail = core.fingerprint_tail(44, 5)
    lower = max(core.room(5, 44), core.room(4, 43), core.room(3, 42))
    rooms = {44: tail + lower}
    rows = []
    for s in range(43, 18, -1):
        candidates = [r['best'] for r in json.loads((HERE/f'stage-{s}.json').read_text())['rows'] if r['best']]
        assert candidates, f'Missing gate at dimension {s}'
        options = []
        for row in candidates:
            reserve = max(F(row['milli'], 1000), rooms[s+1], core.room(5, s), core.room(4, s-1), core.room(3, s-2))
            options.append((F(row['stage_charge']) + reserve, row))
        value, row = min(options, key=lambda x: x[0])
        assert value > rooms[s+1]
        rooms[s] = value
        rows.append(row)
    assert rooms[19] == F(2310299, 2621440)
    assert rooms[19] < F(882, 1000)
    return list(reversed(rows)), rooms, tail, lower


def verify_gate(row):
    s, W, d = row['s'], row['W'], row['d']
    banned, first, protected = core.banned_prefix(s, row['bits'], row['milli'])
    K = 2 * (d - 1 - (banned & ((1 << d) - 1) & ~1).bit_count())
    assert K == row['K']
    E = core.residuals(s)
    ws = core.weights(core.event_segments(E, W), d, row['shift'])
    p, den = row['price'], row['denominator']
    assert den == 64
    if K == 0:
        assert p == 0
        bound = sum(b * n for b, n in ws.items())
    else:
        assert p > 0
        total = K * p
        for b, n in ws.items():
            t = (den * b + p - 1) // p
            total += n * (den * b * t - p * t * (t - 1) // 2)
        bound = total // den
    assert bound == row['upper_bound'] < W
    assert F(row['stage_charge']) == F(W + 30, 1 << s)
    return {'s': s, 'upper_bound': bound, 'W': W, 'K': K, 'protected': protected, 'passed': True}


def main():
    started = time.monotonic()
    rows, rooms, tail, lower = choose_rows()
    checks = []
    for row in rows:
        check = verify_gate(row)
        checks.append(check)
        print(json.dumps(check), flush=True)
    receipt = {
        'scope': 'height-six paper corridor and exact finite arithmetic',
        'root_solved': False,
        'lean_certificate': False,
        'all_finite_gates_passed': True,
        'finite_dimensions': [19, 43],
        'terminal_dimension': 44,
        'terminal_conservative_fingerprint_tail': str(tail),
        'terminal_lower_height_reserve': str(lower),
        'room': {str(s): str(v) for s, v in sorted(rooms.items())},
        'room_at_19': str(rooms[19]),
        'room_at_19_less_than': '441/500',
        'rows': rows,
        'checks': checks,
        'elapsed_seconds': time.monotonic() - started,
        'input_sha256': {},
    }
    inputs = [HERE/'search_height6.py', HERE/'verify_height6.py',
              core.ARCHIVE/'audit/height4-tight-room.json',
              core.ARCHIVE/'resume-departure/height5_corridor.json']
    for path in inputs:
        receipt['input_sha256'][str(path.relative_to(HERE.parent))] = hashlib.sha256(path.read_bytes()).hexdigest()
    (HERE/'height6-corridor-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print('All 25 finite gates and the full room recurrence passed.', flush=True)
    print('Room at dimension 19:', rooms[19], '=', float(rooms[19]), flush=True)


if __name__ == '__main__':
    main()
