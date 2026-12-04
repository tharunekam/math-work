from math import gcd,prod,isqrt
from pathlib import Path
import json


def infinite(n):
    j,s=61,4
    out=[]
    for _ in range(n):
        assert j*j-245*s*s==-199 and s%3==1
        a=(s*s-1)//3
        abc=(a,49*a+3,196*a+13)
        xs=(3,15,784*a+56)
        ys=(2*s*(147*a+10),14*j*(15*a+1),(28*a+1)*(196*a+13)*(392*a+27))
        assert gcd(*abc)==1 and len(set(xs))==3
        assert all(prod(1+c*x for c in abc)==y*y for x,y in zip(xs,ys))
        out.append({'abc':abc,'j':j,'s':s,'x':xs,'y':ys})
        j,s=51841*j+245*3312*s,3312*j+51841*s
    return out


def seeds():
    rows={}
    for name in ['integer','half']:
        for line in Path(name+'-5m.tsv').read_text().splitlines():
            M,D,*r=map(int,line.split())
            ks,mask=r[:3],r[3]
            abc=[(D-M*k)//(k*k) for k in ks]
            assert all(a*k*k==D-M*k for a,k in zip(abc,ks))
            g=gcd(*abc)
            A=tuple(sorted(a//g for a in abc))
            out=rows.setdefault(A,{'abc':A,'marks':{},'sources':[]})
            out['sources'].append([M,D,ks,mask])
            xs=[g*4*D//(M*M)]
            xs += [g*(sum(ks)-ks[i])//M for i in range(3) if mask&(1<<i)]
            for x in xs:
                y2=prod(1+c*x for c in A)
                assert isqrt(y2)**2==y2
                out['marks'][x]=isqrt(y2)
    return list(rows.values())


if __name__=='__main__':
    Path('seed-models.json').write_text(json.dumps(seeds())+'\n')
    print(json.dumps(infinite(3)))
