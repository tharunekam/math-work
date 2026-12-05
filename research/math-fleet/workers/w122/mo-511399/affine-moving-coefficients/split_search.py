"""Check positive abscissas on the split-cubic model list."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip,json,sys
from math import isqrt
from fibers import masks,primes

def check(job):
    row,H=job
    abc,marks,meta=row;_,b,c=abc
    found=dict(marks);bits=(1<<H)-1
    for x in found:
        if x<=H:bits&=~(1<<(x-1))
    for p in primes:
        a,z=masks(p,1,H);f,u=masks(p,b%p,H);g,v=masks(p,c%p,H)
        bits&=~((a^f^g)&~(z|u|v))
        if not bits:break
    count=0
    while bits:
        q=bits&-bits;bits^=q;x=q.bit_length();count+=1
        w=(1+x)*(1+b*x)*(1+c*x);y=isqrt(w)
        if w==y*y:found[x]=y
    if len(found)>=6:print('SIX',abc,found,flush=True)
    return {'abc':abc,'meta':meta,'limit':H,'survivors':count,'marks':sorted(found.items())}

if __name__=='__main__':
    source,limit,out=sys.argv[1:];total=Counter();checks=0
    with open(source) as src, gzip.open(out,'wt') as f, ProcessPoolExecutor(2) as pool:
        for row in pool.map(check,((json.loads(l),int(limit)) for l in src),chunksize=6):
            print(json.dumps(row,separators=(',',':')),file=f)
            total[len(row['marks'])]+=1;checks+=row['survivors']
            if len(row['marks'])>=5:print('FIVE+',row['abc'],[x for x,y in row['marks']],flush=True)
    print(json.dumps({'histogram':total,'direct_survivor_checks':checks}))
