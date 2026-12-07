from pathlib import Path
from itertools import combinations
from hashlib import sha256
from collections import Counter
import sys,json

path=Path(sys.argv[1]);b=path.read_bytes()
assert sha256(b).hexdigest()=='7f343f5af2967787eb5a82d499597f5e7e617d7591147d4a6a42044a81b8fdc8'
out=[]
for idx,w in enumerate(b.decode().splitlines()):
    n=18
    edges=[t for t,bit in zip(combinations(range(n),3),w,strict=True)if bit=='1']
    deg=Counter(i for t in edges for i in t)
    assert len(edges)==486 and set(deg.values())=={81}
    co=Counter(pair for t in edges for pair in combinations(t,2))
    bad=[(i,j)for i,j in combinations(range(n),2)if co[i,j] not in (9,10)]
    def greedy_matching():
        seen=0;matching=[]
        for i,j in bad:
            bits=(1<<i)|(1<<j)
            if seen&bits:continue
            seen|=bits;matching.append([i,j,co[i,j]])
        return matching
    matching=greedy_matching()
    q=[v for v in combinations(range(n),16) if all((i,j) not in bad for i,j in combinations(v,2))]
    out.append(dict(catalogue_index=idx,codegrees=dict(sorted(Counter(co.values()).items())),
                    bad_matching=matching,full_sixteen_cliques=len(q)))
assert len(out)==16 and all(len(m["bad_matching"])>=8 and m["full_sixteen_cliques"]==0 for m in out)
print(json.dumps(dict(order18_models=len(out),by_model=out,total_cliques=sum(q['full_sixteen_cliques']for q in out)),indent=2))
