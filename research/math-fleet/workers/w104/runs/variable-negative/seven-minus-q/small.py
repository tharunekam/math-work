"""Find the three short-field exceptions to the trace-one search strategy."""
from verify import arithmetic
from random import Random
from pathlib import Path
rows=[]
for m,low in [(7,3),(9,3),(11,5)]:
    q=1<<m
    _,power=arithmetic(m,low)
    rng=Random(14045+m)
    seen=set()
    buckets={}
    while True:
        x=rng.randrange(q*q//2)*2
        if x in seen:continue
        seen.add(x)
        # On nonzero x, x^(7-q) = x^8 / x^(q+1).
        e=q*q-1+7-q
        y=power(x,e)^power(x^1,e)
        arr=buckets.setdefault(y,[])
        arr.append(x)
        if len(arr)==3:
            rows.append(' '.join(map(str,[m,low,y,*arr])))
            break
(Path(__file__).resolve().parent/'small.txt').write_text('\n'.join(rows)+'\n')
