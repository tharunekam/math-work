"""Recover all one-slope replacements preserving at least four fixed inputs, within H."""
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
import argparse,json,sys
from concurrent.futures import ProcessPoolExecutor,as_completed
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'inverse'))
from inverse import solutions,kernel

def candidates(removed,r,s,ceiling):
    kr,ks=kernel(removed*r+1),kernel(removed*s+1)
    A=s*kr;B=r*ks;N=s-r;g=gcd(gcd(A,B),N)
    A//=g;B//=g;N//=g
    out=set()
    for U,v in solutions(A*B,A*N,isqrt((s*ceiling+1)//ks)):
        u,rem=divmod(U,A)
        if rem:continue
        c,rem=divmod(kr*u*u-1,r)
        if rem or not 1<=c<=ceiling:continue
        assert ks*v*v==s*c+1
        out.add(c)
    return out

def one(task):
    d,idx,height,need=task;old=d['abc'][idx];a,b=sorted(d['abc'][:idx]+d['abc'][idx+1:])
    marks=[x for x,y in d['marks']]
    assert len(marks)>=need>=3 and marks==sorted(set(marks))
    assert all(prod(1+q*x for q in d['abc'])==y*y for x,y in d['marks'])
    squareclass=[kernel(old*x+1) for x in marks]
    tables=[]
    allc=set()
    for r,s in combinations(marks[:len(marks)-need+2],2):
        values=candidates(old,r,s,height);assert old>height or old in values
        tables.append(dict(anchors=[r,s],count=len(values)));allc.update(values)
    retained=[]
    for c in sorted(allc):
        if c in (a,b):continue
        good=[]
        for x,k in zip(marks,squareclass):
            t,rem=divmod(1+c*x,k)
            if rem==0 and (y:=isqrt(t))**2==t:
                t=(1+a*x)*(1+b*x)*(1+c*x);Y=isqrt(t);assert Y*Y==t
                good.append([x,Y])
        if len(good)>=need:retained.append(dict(abc=sorted((a,b,c)),replacement=c,marks=good))
    return dict(source=d['abc'],removed=old,height=str(height),needed=need,pairs=tables,union=len(allc),retained=retained)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('table',type=Path);p.add_argument('out',type=Path);p.add_argument('digits',type=int);p.add_argument('--need',type=int,default=4);t=p.parse_args()
    rows=json.loads(t.table.read_text())
    done={(tuple(z['source']),z['removed']) for z in map(json.loads,t.out.read_text().splitlines())} if t.out.exists() else set()
    tasks=[(r,i,10**t.digits,t.need) for r in rows for i in range(3) if (tuple(r['abc']),r['abc'][i]) not in done]
    with ProcessPoolExecutor(max_workers=3) as pool,t.out.open('a',buffering=1) as out:
        for job in as_completed([pool.submit(one,k) for k in tasks]):
            r=job.result();out.write(json.dumps(r,separators=(',',':'))+'\n')
            for v in r['retained']:
                if v['replacement']!=r['removed']:print('SURVIVOR',r['source'],v,flush=True)

    complete=sorted(map(json.loads,t.out.read_text().splitlines()),key=lambda r:(r['source'],r['removed']))
    assert len(complete)==len(rows)*3 and all(int(r['height'])==10**t.digits and r.get('needed',4)==t.need for r in complete)
    for row in complete:row['needed']=t.need
    tmp=t.out.with_name(t.out.name+'.tmp')
    tmp.write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in complete))
    tmp.replace(t.out)
