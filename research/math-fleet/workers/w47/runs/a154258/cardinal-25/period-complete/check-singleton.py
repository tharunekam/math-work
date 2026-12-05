"""Compare the two free-singleton relaxations with brute-force assignments."""
from random import Random
from itertools import product
import json
import subprocess
import sys
from singleton import exact_search


def check(binary):
    rng=Random(4321)
    stats=[0,0]
    for _ in range(640):
        n=rng.randrange(1,14)
        k=rng.randrange(0,5)
        slots=rng.randrange(0,5)
        cols=[[rng.randrange(rng.randrange(2,6)) for i in range(n)] for j in range(k)]
        masks=[]
        for col in cols:
            masks.append(tuple(sum(1<<i for i,v in enumerate(col) if v==c) for c in sorted(set(col))))
        brute=any(sum(not any(col[i]==c for col,c in zip(cols,assignment)) for i in range(n))<=slots
                  for assignment in product(*(set(col) for col in cols)))
        lines=[f"{n} {k} {slots}"]
        # Compress arbitrary labels. The native reader requires width <= n.
        for col in cols:
            labels={v:a for a,v in enumerate(sorted(set(col)))}
            lines.append(" ".join(map(str,[len(labels),*(labels[v] for v in col)])))
        out=subprocess.check_output([binary,"100000"],input="\n".join(lines)+"\n",text=True)
        assert bool(int(out.split()[0]))==brute
        relaxed,_=exact_search(list(range(n)),masks,slots,100000)
        # A complete partition whose residual maximum is one permits any
        # one still-active point. Replacing that row by one slot is exact.
        assert relaxed==brute
        stats[int(brute)]+=1
    print(json.dumps(dict(seed=4321,cases=sum(stats),negative=stats[0],positive=stats[1])))


if __name__=="__main__":check(sys.argv[1])
