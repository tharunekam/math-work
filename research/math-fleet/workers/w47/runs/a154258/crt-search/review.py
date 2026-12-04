"""Independent reconstruction of each improved arithmetic minimum and each window count."""
import json
from pathlib import Path
from sympy import isprime

here = Path(__file__).resolve().parent
config = json.loads((here/'classes.json').read_text())
modulus = config['modulus']
residues = [e['r'] for e in config['classes']]
results = []


def witnesses(n):
    fibs = {2: 1, 3: 2}
    i = 3
    while fibs[i] <= n:
        fibs[i+1] = fibs[i] + fibs[i-1]
        i += 1
    # Independent full enumeration over actual indices; no wheel rejection
    # or Montgomery implementation from the search is used in this replay.
    reps = {}
    for s, v in fibs.items():
        for t, w in fibs.items():
            p = n-v-w*w
            if p>=3 and p%2 and (v%2 or w%2) and isprime(p):
                reps[p] = [int(p),s,t]
    return [reps[p] for p in sorted(reps)]


for name in ('short','middle','high'):
    rows = (here/(name+'.log')).read_text().splitlines()
    metadata = list(map(int,rows[-1].split()[1:]))
    lo,hi,classes,total,minimum,best_n = metadata
    expected = sum((hi-r)//modulus-(lo-1-r)//modulus for r in residues)
    assert total == expected and classes == len(residues) == len(set(residues))
    for row in rows[:-1]:
        tokens=row.split()
        n = int(tokens[3]); count = int(tokens[1])
        assert lo<=n<=hi and n%modulus in residues
        assert len(witnesses(n)) == count
    best = witnesses(best_n)
    assert len(best)==minimum and minimum>0
    results.append(dict(low=lo,high=hi,classes=classes,inputs=total,minimum=minimum,
                        representative=best_n,witnesses=best,improved_minima_rechecked=len(rows)-1))
print(json.dumps(results,indent=2))
