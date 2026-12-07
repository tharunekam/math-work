"""Check every rational coefficient against the original selected sites and 4-AP geometry."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
ranks = (root.parent/'build'/'small.bin').read_bytes()
assert len(ranks) == 1 << 20
assert hashlib.sha256(ranks).hexdigest() == 'e7d07c87809a9c40c6c9d5042ffb881e4ec54879a2295368f279e5d93c02c1e5'
rows = [sum(1 << (a+j*d) for j in range(4)) for d in range(1,30) for a in range(90-3*d)]
right = ((1<<45)-1)<<45

def sites(word):
    while word:
        first = word & -word
        yield first.bit_length()-1
        word ^= first

def forced(w):
    missing = (r & ~w for r in rows)
    return sum(set(v for v in missing if v and v.bit_count() == 1))

def verify(data):
    fixed, limit = int(data['seed']), data['target']
    assert not any(r & fixed == r for r in rows)
    assert fixed.bit_count() == 21
    points = list(sites(right & ~forced(fixed)))
    assert points == data['sites']
    def actual(compressed):
        assert compressed >= 0 and compressed < 1 << len(points)
        return sum(1<<points[i] for i in sites(compressed))
    stats = dict(nodes=0, leaves=0, inequalities=0, max_denominator=0)
    def visit(node, chosen, excluded):
        stats['nodes'] += 1
        available = right & ~(chosen | excluded | forced(chosen))
        if 'site' in node:
            b = 1<<node['site']
            assert b & available
            visit(node['off'], chosen, excluded|b)
            visit(node['on'], chosen|b, excluded)
            return
        den = node['den']
        assert isinstance(den,int) and den >= 1
        stats['leaves'] += 1
        stats['max_denominator'] = max(stats['max_denominator'], den)
        coverage = {j:0 for j in sites(available)}
        cost = 0
        for cell in node['cells']:
            w, mult, bound = actual(cell['v']), cell['mul'], cell['b']
            assert isinstance(mult,int) and mult > 0
            assert w and w & ~available == 0
            if cell['kind'] == 'unit':
                assert w.bit_count() == bound == 1
            elif cell['kind'] == 'ap':
                a,d = cell['a'],cell['d']
                assert 0 <= a and 1 <= d and a+3*d < 90
                ap = sum(1<<(a+i*d) for i in range(4))
                assert ap & ~chosen == w and bound == w.bit_count()-1
            else:
                assert cell['kind'] == 'line'
                a,d,n = cell['a'],cell['d'],cell['n']
                assert 0 <= a and d > 0 and 1 <= n <= 20 and a+(n-1)*d < 90
                m = sum(1<<i for i in range(n) if ((chosen|w)>>(a+i*d))&1)
                z = sum(1<<i for i in range(n) if (chosen>>(a+i*d))&1)
                assert m == cell['m'] and z == cell['z']
                assert w.bit_count() == (m^z).bit_count()
                assert ranks[m]-z.bit_count() == bound
            for i in sites(w):
                coverage[i] += mult
            cost += mult*bound
            stats['inequalities'] += 1
        assert all(v >= den for v in coverage.values())
        assert cost == node['cost']
        assert cost < den*(limit+1-(chosen & right).bit_count())
    visit(data['tree'], fixed, 0)
    return stats

if __name__ == '__main__':
    source = root/'affine-duals.json'
    records = json.loads(source.read_bytes())
    assert [int(r['seed']) for r in records] == [30169697579521,32677034834176]
    assert all(r['target']==15 for r in records)
    results = {r['seed']:verify(r) for r in records}
    print(json.dumps(dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                          results=results),sort_keys=True))
