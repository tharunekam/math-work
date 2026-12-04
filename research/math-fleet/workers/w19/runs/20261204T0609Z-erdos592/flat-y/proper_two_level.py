"""The all-length U(last maximum) construction with its completion property.

No schedule search or bounded enumeration is used.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'frontier'))
from nesting_templates import u_conditions, u_schedule
from height_schedule import ROLES, verify


def proper_two_level_schedule(x, h):
    x = tuple(x)
    assert x and 0 < h <= min(x) and len(set(x)) <= 2
    p = max(i for i, value in enumerate(x) if value == max(x))
    y = (h,) * (len(x) - 1)
    assert u_conditions(x, y, p)
    schedule = u_schedule(x, y, p)
    verify(x, y, max(x), schedule)
    clocks = [0, 0, 0]
    terminal = 2 * len(x) + 1
    for owner, mask, _ in schedule:
        for local, (pair, _) in enumerate(ROLES[owner]):
            if mask & (1 << local):
                clocks[pair] += 1
        # A's final AC and AB cuts are one shared event in U(p).
        assert clocks[1] != terminal or clocks[0] == terminal
    return schedule


if __name__ == '__main__':
    import json
    examples = [
        ((1,) * 40 + (2,), 1),
        ((2,) + (1,) * 40, 1),
        ((2, 5, 2, 2) * 30 + (2, 2, 2), 2),
    ]
    result = []
    for x, h in examples:
        schedule = proper_two_level_schedule(x, h)
        result.append({'x_gaps': len(x), 'h': h, 'events': len(schedule),
                       'AC_terminal_implies_AB_terminal_at_every_prefix': True})
    print(json.dumps({'formula_examples': result, 'target_search_used': False}))
