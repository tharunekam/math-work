"""All-gap proof certificate for failure of the no-early-C-finish normal form.

This checks a restriction of the established synchronous finite model, not an
obstruction to the unrestricted model or to an ordinal Ramsey relation.
"""
import hashlib
import json
import sys
from collections import deque
from pathlib import Path

FRONTIER = Path(__file__).resolve().parents[1] / 'frontier'
sys.path.insert(0, str(FRONTIER))
from certificate_check import transitions
from height_schedule import solve, verify


def boundary(state, ends):
    return state[1] == ends[1] and state[2] == ends[2] and state[0] < ends[0]


def proper_transitions(state, profiles, height):
    ends = tuple(len(x) + len(y) + 2 for x, y in profiles)
    if not boundary(state, ends):
        yield from transitions(state, profiles, height)


def generate(profiles, height):
    reached = {(0,) * 9}
    queue = deque(reached)
    while queue:
        state = queue.popleft()
        for nxt in proper_transitions(state, profiles, height):
            if nxt not in reached:
                reached.add(nxt)
                queue.append(nxt)
    return sorted(reached)


def check(data):
    states = {tuple(s) for s in data['states']}
    profiles, height = data['profiles'], data['height']
    ends = tuple(len(x) + len(y) + 2 for x, y in profiles)
    assert (0,) * 9 in states
    assert all(s[:3] != ends for s in states)
    count = 0
    for state in states:
        for nxt in proper_transitions(state, profiles, height):
            assert nxt in states
            count += 1
    x, y = profiles[0]
    assert all(p == profiles[0] for p in profiles)
    assert verify(x, y, height, data['unrestricted_schedule'])
    return {
        'status': 'NO_COMPLETION_WITHOUT_EARLY_C_FINISH',
        'states': len(states),
        'all_gap_transitions_checked': count,
        'early_C_boundary_states': sum(boundary(s, ends) for s in states),
        'unrestricted_positive_certificate': True,
        'lean_verified': False,
        'ordinal_ramsey_obstruction': False,
    }


if __name__ == '__main__':
    for x, h, name in [((2, 1), 3, 'proper-c3'), ((2, 3, 3, 2, 1), 1, 'proper-c6')]:
        y = (h,) * (len(x) - 1)
        profiles = [[list(x), list(y)]] * 3
        k = max(max(x), h)
        schedule, _ = solve(x, y, k)
        assert schedule is not None
        data = {
            'claim': 'Every completion in the finite synchronous model uses the early-C-finish handoff.',
            'height': k,
            'profiles': profiles,
            'transition_source_sha256': hashlib.sha256((FRONTIER/'certificate_check.py').read_bytes()).hexdigest(),
            'states': generate(profiles, k),
            'unrestricted_schedule': schedule,
        }
        data['receipt'] = check(data)
        out = Path(__file__).with_name(name + '.json')
        out.write_text(json.dumps(data, separators=(',', ':')) + '\n')
        print(json.dumps({'path': str(out), **data['receipt']}))
