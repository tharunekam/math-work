"""Independent combinatorial certificate for coverage of all 58 choose 6 choices."""
from sweep import *
from pair_bound import bound
from math import comb
reports=json.loads((DIR/'hpz-expanded.json').read_bytes())
source=[((Q(x)-1696419)/9,Q(y)/27) for x,y in reports['fullPoints'] if Q(x)>1860282]
z=json.loads((DIR/'hpz-result.json').read_bytes());H=Q(z['graph']['H']); A,B=583680,18207
bad=set()
for i,j in combinations(range(len(source)),2):
    b=bound(A,B,[source[i],source[j]])
    if b is None or b[0]>H:bad.add((i,j))
# Direct join of sorted cliques by appending a larger adjacent vertex.
cliques=[(i,) for i in range(len(source))];hist=[len(cliques)]
for k in range(2,7):
    cliques=[c+(j,) for c in cliques for j in range(c[-1]+1,len(source)) if all((i,j) in bad for i in c)]
    hist.append(len(cliques))
assert hist[-1]==0
assert all((9*x+1696419)**3-9494304273243*(9*x+1696419)+11224300076670688758==(27*y)**2 for x,y in source)
p=json.loads((DIR/'hpz-outer-1e120.json').read_bytes())
assert [(int(9*x+1696419),int(27*y)) for x,y in source]==[tuple(q) for q in p['outer']]
controls=list(map(json.loads,(DIR/'campbell-images.jsonl').read_bytes().splitlines()))
assert all(m['map']=='double' or m['status']=='no_full_rational_2torsion' for m in controls)
print(json.dumps(dict(subsets=comb(len(source),6),badCliqueCountsFromOneToSix=hist,normRecords=sum(p['normCounts'].values()),sourceOuterPoints=len(source),campbellDoubles=sum(r['map']=='double' for r in controls),nonsplitQuotients=sum(r['map']=='nonsplit' for r in controls)),separators=(',',':')))
