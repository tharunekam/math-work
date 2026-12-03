"""Finite exact Pareto frontiers for signed binary digits; research evidence only."""
from pathlib import Path
import json

def prune(pairs):
    best = {}
    for p, n in pairs:
        best[p] = min(n, best.get(p, n))
    out = []
    last = 10**9
    for p, n in sorted(best.items()):
        if n < last:
            out.append((p, n))
            last = n
    return tuple(out)

frontiers = [((0, 0),), ((1, 0),)]
first = {1: 1}
limit = 1000000
for value in range(2, limit + 1):
    if value % 2 == 0:
        f = frontiers[value // 2]
    else:
        f = prune([(p + 1, n) for p, n in frontiers[(value - 1) // 2]] +
                  [(p, n + 1) for p, n in frontiers[(value + 1) // 2]])
    frontiers.append(f)
    cost = min(max(p, n) for p, n in f)
    first.setdefault(cost, value)
    if cost >= 6:
        break

result = {'scope':'Finite exact signed-digit Pareto computation, not an infinite theorem.',
    'through':value,'first_positive_value_by_minimax_cost':first,
    'frontiers_at_first_values':{str(h):frontiers[n] for h,n in first.items()},
    'recurrence':'even n: frontier(n/2); odd n>1: +1 then frontier((n-1)/2), or -1 then frontier((n+1)/2). Dominated pairs removed.',
    'warning':'Binary powers in a signed representation must separately be checked against the available prefix before applying to S.'}
path = Path(__file__).with_suffix('.json')
path.write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(result))
