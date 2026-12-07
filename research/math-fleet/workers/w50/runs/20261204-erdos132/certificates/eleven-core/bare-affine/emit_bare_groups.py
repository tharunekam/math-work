import json
from pathlib import Path
from itertools import combinations

here = Path(__file__).resolve().parent
charts = json.loads((here.parent / 'four-coefficient-spokes.json').read_text())
prefix = (here / 'BareGroups.in').read_text()
names = ['.a', '.b', '.c', '.d']

def vec(xs):
    return '(Vec.mk ' + ' '.join(('(pos ' if q >= 0 else '(neg ') + str(abs(q)) + ')'
                                 for q in [*xs, *[0] * (4 - len(xs))]) + ')'

def multiply(m, u, v):
    n = len(m)
    t = [0] * (2*n-1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            t[i+j] += a*b
    for i in range(len(t)-1, n-1, -1):
        for j, c in enumerate(m):
            t[i-n+j] -= c*t[i]
    return t[:n]

def witness(v):
    index = next(i for i, x in enumerate(v) if x)
    x = v[index]
    return '%s %s %d' % (names[index], '.above' if x > 0 else '.below', abs(x)-1)

proofs = []
denominators = comparisons = 0
for chart in charts:
    name = 'r%d_%d' % (chart['id'], chart['index'])
    m = chart['modulus']
    groups = chart['groups']
    for i, u in enumerate(groups):
        den = u['denominator']
        proofs.append((name + '_den%d' % i, 'nonzeroAt %s %s' % (vec(den), witness(den))))
        denominators += 1
    for (i, u), (j, v) in combinations(enumerate(groups), 2):
        a, b, c, d = u['numerator'], u['denominator'], v['numerator'], v['denominator']
        diff = [x-y for x, y in zip(multiply(m,a,d), multiply(m,c,b))]
        term = '(cross %s %s %s %s %s %s)' % (names[len(m)-1], *map(vec, [m,a,b,c,d]))
        proofs.append((name + '_pair%d_%d' % (i,j), 'nonzeroAt %s %s' % (term, witness(diff))))
        comparisons += 1

assert (denominators, comparisons) == (330, 312)
for page, offset in enumerate(range(0, len(proofs), 32)):
    source = prefix
    for name, conclusion in proofs[offset:offset+32]:
        source += 'theorem %s :\n    %s := rfl\n#print axioms %s\n\n' % (name, conclusion, name)
    (here / ('Groups%02d.lean' % page)).write_text(source + 'end Erdos132.BareGroups\n')
