"""Enumerate the simultaneous spatial state map for every periodic three-symbol word."""
import json


def transition(code, p):
    digits = []
    for _ in range(p):
        digits.append(code % 3)
        code //= 3
    following = []
    for t, x in enumerate(digits):
        center = x == 2
        disjunction = x != 0
        west = (digits[(t + 1) % p] == 2) ^ disjunction
        following.append(int(west) + int(west or center))
    assert not any(x == 1 and following[(t + 1) % p] == 0 for t, x in enumerate(following))
    return sum(x * 3**t for t, x in enumerate(following))


def census(p):
    states = 3**p
    nxt = [transition(i, p) for i in range(states)]
    onset = [-1] * states
    period = [0] * states
    for start in range(states):
        if onset[start] >= 0:
            continue
        path, local, x = [], {}, start
        while onset[x] < 0 and x not in local:
            local[x] = len(path)
            path.append(x)
            x = nxt[x]
        if onset[x] < 0:
            j = local[x]
            for y in path[j:]:
                onset[y] = 0
                period[y] = len(path) - j
            path = path[:j]
        for y in reversed(path):
            onset[y] = 1 + onset[nxt[y]]
            period[y] = period[nxt[y]]
    span = [a + b for a, b in zip(onset, period)]
    roots = []
    for start, mu in enumerate(onset):
        if mu:
            continue
        x = nxt[start]
        while x > start:
            x = nxt[x]
        if x == start:
            roots.append([start, period[start]])
    return dict(p=p, states=states, recurrent=sum(length for _, length in roots),
                cycles=len(roots), maxCycle=max(period), smallest=roots)


if __name__ == "__main__":
    print(json.dumps([census(p) for p in range(1, 13)], indent=2))
