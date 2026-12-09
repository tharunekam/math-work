"""Thirteen/seven to twelve/seven extension specialization with generic sparse witnesses.
Run against alonamit1729/planar-distance-sets 78a847bf10c6e12b12b89091d19947b1f828e500."""
import inspect
import json
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / 'fourteen'))
import fourteen as ff
import fewdist as fd


def obstruction(K):
    P = K.points
    triples = list(combinations(range(len(P)), 3))
    lines = [t for t in triples if K.collinear(*(P[i] for i in t))]
    def midpoint(i, j, k):
        return all(P[i][u]+P[k][u]==2*P[j][u] for u in (0, 1))
    ap = sum(any(midpoint(t[j-1], t[j], t[(j+1)%3]) for j in range(3)) for t in lines)
    if ap > 1:
        return 'progressions'
    if any(len(set(a+b)) == 4 for a, b in combinations(lines, 2)):
        return 'line'
    for t in triples:
        if t in lines:
            continue
        z = fd._locate(K, t, ff.QS(0), ff.QS(0), ff.QS(0))
        radius = K.d2(z, P[t[0]])
        if sum(K.d2(z, p) == radius for p in P) >= 5:
            return 'circle'
    return 'open'


def exact_source():
    s = inspect.getsource(ff.special_values)
    def replace(a, b):
        nonlocal s
        assert s.count(a) == 1
        s = s.replace(a, b)
    replace('def special_values(pattern, lengths, need=NEED):',
            'def specialize(pattern, lengths, need, palette, physical):')
    replace('b = 7 - len(old)', 'b = palette - len(old)')
    replace('assert len(newv) > b, "six candidates that fit together for every s"',
            'if len(newv) <= b:\n            physical(K.with_points(Y))\n            continue')
    env = dict(vars(ff))
    exec(s, env)
    return env['specialize']


specialize = exact_source()
for row in json.load(open(sys.argv[2])):
    i, p = row['i'], tuple(row['w'])
    start = time.time()
    lengths, missed, chart = ff.parametrise(p, row['basis'])
    obstructions = Counter()
    generic12 = []
    def record(K):
        result = obstruction(K)
        obstructions[result] += 1
        if result == 'open':
            generic12.append(K)
    factors, generic = specialize(p, lengths, 4, 7, record)
    initial = len(factors)
    child_stats = []
    for K in generic12:
        old = [ff.QS(1)]
        word = []
        for x,y in combinations(K.points, 2):
            d = K.d2(x,y)
            if d not in old:
                old.append(d)
            word.append(old.index(d))
        for x,y in combinations([ff.QS(0)]+old,2):
            q=ff._numerator(x-y)
            if q is not None and q.degree()>0:
                for h,_ in q.factor_list()[1]:
                    if h.degree()>0 and h.count_roots()>0:
                        factors.add(h.monic())
        bad = []
        def full(K):
            reason = obstruction(K)
            if reason=='open':
                bad.append(len(K.points))
        child,n = specialize(tuple(word),old,6,8,full)
        assert not bad, ('generic sparse eighteen-site family',i,bad)
        factors |= child
        child_stats.append([n,len(child)])
    polys = sorted(factors, key=lambda q:(q.degree(),str(q.as_expr())))
    vs = [ff.at_value(p,lengths,q) for q in polys]
    vs += [fd.LengthSolution(p,qs) for qs in missed if all(v and qs.count(v)==1 for v in qs)]
    out = dict(i=i, generic=generic, diagram=chart, first=initial, universal=dict(obstructions),
               children=child_stats, factors=[[str(x) for x in reversed(q.all_coeffs())] for q in polys],
               values=[s.to_json() for s in vs if s is not None and s.embeddings])
    Path(f'flex12-{i}.json').write_text(json.dumps(out,separators=(',',':')))
    print(i,generic,len(polys),out['universal'],len(out['values']),round(time.time()-start,1),flush=True)
