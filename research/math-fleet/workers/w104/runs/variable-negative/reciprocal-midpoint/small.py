"""Find the three short-field exceptions to the trace-one search strategy."""
import runpy
from pathlib import Path
base=Path(__file__).resolve().parent.parent
source=next(d/'verify.py' for d in [base/'seven-minus-q',base/'seven-q-minus-one'] if d.is_dir())
arithmetic=runpy.run_path(str(source))['arithmetic']
from random import Random
from pathlib import Path
rows=[]
for m,low in [(9,3)]:
    q=1<<m
    _,power=arithmetic(m,low)
    rng=Random(14045+m)
    seen=set()
    buckets={}
    while True:
        x=rng.randrange(q*q//2)*2
        if x in seen:continue
        seen.add(x)
        e=q*q-1+(1<<((m+3)//2))-q-1
        y=power(x,e)^power(x^1,e)
        arr=buckets.setdefault(y,[])
        arr.append(x)
        if len(arr)==3:
            rows.append(' '.join(map(str,[m,low,y,*arr])))
            break
(Path(__file__).resolve().parent/'small.txt').write_text('\n'.join(rows)+'\n')
