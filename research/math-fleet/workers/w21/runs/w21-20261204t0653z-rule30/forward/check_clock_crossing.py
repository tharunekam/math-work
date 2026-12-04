"""Exact Boolean temporal orbits; compare settling ages with the center crossing."""
import json
from dataclasses import dataclass


@dataclass
class Trace:
    pre: list
    cycle: list

    def at(self, t):
        return self.pre[t] if t < len(self.pre) else self.cycle[(t-len(self.pre)) % len(self.cycle)]


def next_trace(a, b, initial=0):
    # Both clock periods are powers of two. Beyond start, a whole period
    # acts on the one unknown current bit by a single deterministic map.
    start = max(len(a.pre), len(b.pre))
    period = max(len(a.cycle), len(b.cycle))
    assert period % len(a.cycle) == period % len(b.cycle) == 0
    z = [initial]
    for t in range(start + 4*period):
        z.append(a.at(t) ^ (b.at(t) | z[-1]))
    if z[start] == z[start+period]:
        s, q = start, period
    elif z[start] == z[start+2*period]:
        s, q = start, 2*period
    else:
        assert z[start+period] == z[start+2*period]
        s, q = start+period, period
    while q > 1 and z[s:s+q//2] == z[s+q//2:s+q]:
        q //= 2
    while s > 0 and z[s-1] == z[s-1+q]:
        s -= 1
    trace = Trace(z[:s], z[s:s+q])
    assert all(trace.at(t)==val for t,val in enumerate(z))
    return trace


def main(depth=1024):
    # D_0(t)=1. D_1(0)=0 and D_1(t+1)=1. Each has its minimal clock.
    a, b = Trace([], [1]), Trace([0], [1])
    meta = [(0,1,1), (1,1,1)]
    for _ in range(2, depth+1):
        a,b = b,next_trace(a,b)
        meta.append((len(b.pre),len(b.cycle),b.cycle[0] if len(b.cycle)==1 else None))
    pairs = []
    for j in range(depth-1):
        if meta[j][2] != 0:
            continue
        assert meta[j+2][2] == 1
        pairs.append(dict(j=j, white_onset=meta[j][0], black_onset=meta[j+2][0],
                          on_time=meta[j][0] <= j and meta[j+2][0] <= j+2))
    early = [r["j"] for r in pairs if r["on_time"]]
    print(json.dumps(dict(max_depth=depth, completed_pairs=len(pairs),
                          centers_forced_by_settled_pair=early, pairs=pairs,
                          scope="Exact eventual colors and onsets only through depth bound; no unbounded assertion."), indent=2))


if __name__ == "__main__":
    main()
