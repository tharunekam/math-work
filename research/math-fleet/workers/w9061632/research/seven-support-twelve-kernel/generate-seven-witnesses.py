"""Produce position-aligned row-permutation witnesses for the 12-point planner."""
import itertools, json, re, sys
from pathlib import Path

root = Path(__file__).resolve().parent
core_source = Path(sys.argv[1]).read_text()
models = json.loads((root/'models-7.json').read_bytes())
parts = re.findall(r'^def corePart[0-9]+ : List \(List Nat\) := (.+)$', core_source, re.M)
assert len(parts) == 22
cores = [core for part in parts for core in json.loads(part)]
lookup = {}
for model_id, family in enumerate(models):
    misses = [(a,b) for a,b in itertools.combinations(family,2) if not a & b]
    [last] = [i for i in range(7) if all(family[i] in e for e in misses)]
    for labels in itertools.permutations(i for i in range(7) if i != last):
        order = (*labels,last)
        cols = tuple(sorted(sum((family[i] >> p & 1) << j for j,i in enumerate(order))
                            for p in range(12)))
        value = model_id + 64 * sum(label << (3*j) for j,label in enumerate(order))
        old = lookup.setdefault(cols,value)
        assert old % 64 == model_id
assert len(lookup) == 14130
def forms(core):
    degrees = [sum(mask >> j & 1 for mask in core) for j in range(6)]
    for counts in itertools.product(*(range(max(0,3-d),6-d) for d in degrees)):
        base = [*core, *(1 << i for i,n in enumerate(counts) for _ in range(n))]
        opts = [*core, *(1 << i for i,n in enumerate(counts) if n)]
        room = 12-len(base)
        cost = sum((n+d)*(n+d-1)//2-1 for n,d in zip(counts,degrees))
        if room < 0 or cost + 2 > 23:
            continue
        for n in range(6):
            extra = n+room
            if not (3 <= extra <= 5 and cost+extra*(extra-1)//2-1 <= 23):
                continue
            for selected in itertools.combinations(opts,n):
                if any(a & b for a,b in itertools.combinations(selected,2)):
                    continue
                cols = [*base]
                for a in selected:
                    cols[cols.index(a)] = a+64
                yield tuple(sorted(cols + [64]*room))
groups = []
visited = set()
for core in cores:
    seq = list(forms(core))
    assert visited.isdisjoint(seq)
    visited.update(seq)
    groups.append([core,[lookup[q] for q in seq]])
assert visited == set(lookup)
print(json.dumps(dict(total=len(visited),cores=len(cores),maximum=max(len(v) for _,v in groups))))
(root/'rank-seven-witnesses.json').write_text(json.dumps(groups,separators=(',',':'))+'\n')
