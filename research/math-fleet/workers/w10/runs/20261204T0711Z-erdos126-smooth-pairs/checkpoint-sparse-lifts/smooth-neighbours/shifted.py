"""A positive two-anchor lift with a common variable shift. Only prospective pair numerators are tested."""
from pathlib import Path
from fractions import Fraction
from math import prod,lcm
import json,sys
from oriented import primes
here=Path(__file__).resolve().parent
def search(y,u):
    xs=[tuple(map(int,l.split()))for l in (here/f'seed-{y}.txt').read_text().splitlines()]
    P=prod(p for p in primes if p<=y)
    maxnum=2*10**10*y+u*y*y+1;multiple=P**maxnum.bit_length()
    smooth=lambda k:k>0 and multiple%k==0
    assert smooth(u)
    t=Fraction(u-1,2);T=[(a,b)for a,b in xs if a>b*t and Fraction(a,b) not in (u-1,u)]
    nb=[0]*len(T);edges=0
    for i,(a,b)in enumerate(T):
        for j in range(i):
            c,d=T[j]
            if smooth(a*d+b*c-(u-1)*b*d):
                nb[i]|=1<<j;nb[j]|=1<<i;edges+=1
    nodes=0;best=[]
    def visit(cand,cur):
        nonlocal best,nodes
        nodes+=1
        if len(cur)>len(best):best=cur[:]
        if len(cur)+cand.bit_count()<=len(best):return
        rem=cand;seq=[];colors=[];col=0
        while rem:
            allowed=rem;col+=1
            while allowed:
                b=allowed&-allowed;k=b.bit_length()-1
                seq.append(k);colors.append(col);rem^=b;allowed&=~(nb[k]|b)
        for j,col in zip(reversed(seq),reversed(colors)):
            if len(cur)+col<=len(best):return
            visit(cand&nb[j],cur+[j]);cand&=~(1<<j)
    visit((1<<len(T))-1,[])
    source=[T[j]for j in best];rational=[t,t+1]+[Fraction(a,b)-t for a,b in source]
    scale=lcm(*(x.denominator for x in rational))
    vals=sorted({int(scale*x)for x in rational});assert len(vals)==len(rational)
    used=set()
    for i,a in enumerate(vals):
        for b in vals[:i]:
            n=a+b
            for p in primes:
                if p>y:break
                if n%p==0:used.add(p)
                while n%p==0:n//=p
            assert n==1
    return dict(y=y,u=u,translation=str(t),seeds=len(T),edges=edges,nodes=nodes,positive_vertices=sum(x>0 for x in vals),uncentered_anchors=source,scale=scale,integer_vertices=vals,actual_prime_support=sorted(used))
if __name__=='__main__':
    for y in map(int,sys.argv[1:]):
        Y=[2,3,4,6,8,9,12,16,24,36,64,81,128,256]
        rows=[]
        for u in Y:
            r=search(y,u);rows.append(r)
            print(y,u,r['positive_vertices'],r['edges'],r['nodes'],flush=True)
        (here/f'variable-{y}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
