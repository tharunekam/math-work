"""Census just the real-output conditions at one representative per Frobenius orbit."""
from collections import Counter,defaultdict
from math import gcd
from array import array
import sys

def census(m,poly):
    q=1<<m;size=q*q;N=size-1
    exp=array('I');logs=array('i',[-1])*size;x=1
    for i in range(N):
        assert logs[x]<0,(m,poly,i)
        exp.append(x);logs[x]=i;x<<=1
        if x&size:x^=poly
    assert x==1
    exp+=exp
    def power(x,e):
        return exp[logs[x]*e%N] if x else 0
    def ratio(x,y):
        return exp[logs[x]-logs[y]+N] if x else 0
    base={0,*exp[0:N:q+1]}
    ordinary=[(logs[x],logs[x^1]) for x in base if x>1 and not x&1]
    trace=[]
    for i in range(0,N,q-1):
        u=exp[i]
        if u==1:continue
        x=ratio(1,u^1)
        if x&1:continue
        trace.append((x,logs[x],logs[x^1],u^power(u,q)))
    assert len(ordinary)==q//2-1 and len(trace)==q//2
    counts=Counter();examples={}
    for d in range(1,N):
        if gcd(d,N)!=1 or any(((d<<j)%N)<d for j in range(1,m*2)):continue
        counts['orbits']+=1
        both=Counter({1:1})
        for i,j in ordinary:both[exp[i*d%N]^exp[j*d%N]]+=1
        if max(both.values())>2:continue
        occupied=defaultdict(list)
        for x,i,j,h in trace:
            xd=exp[i*d%N];g=xd^exp[j*d%N]
            occupied[g].append((x,xd,h));both[g]+=1
        if max(both.values())>2:continue
        counts['passed_slices']+=1
        collisions=[(g,xs[0],xs[1]) for g,xs in occupied.items() if len(xs)==2]
        if 2*q+8*len(collisions)>4*(q-1):continue
        counts['passed_mass']+=1
        outside=base-{0}-set(both)
        if 2*len(collisions)>len(outside):reason='vertex_count'
        else:
            product_counts=Counter()
            labels=[]
            for g,(v,V,h),(z,Z,k) in collisions:
                w=v^z;B=V^Z
                b=ratio(B,power(w,d));c=ratio(B^g,power(w^1,d))
                p=power(ratio(h,h^k),d)^power(ratio(k,h^k),d)
                assert exp[logs[b]+logs[c]]==p
                product_counts[p]+=1
                labels.extend((b,c))
            if any(2*n>sum(ratio(p,b) in outside for b in outside) for p,n in product_counts.items()):reason='product_capacity'
            elif len(set(labels))!=len(labels) or not set(labels)<=outside:reason='exact_labels'
            else:reason='passed_all_real'
        counts[reason]+=1
        examples.setdefault(reason,d)
    print(f'm={m} orbits={dict(counts)} representatives={examples}',flush=True)

if __name__=='__main__':
    polynomials={5:0x409,6:0x1053,7:0x4443,8:0x1100b,9:0x40081,10:0x100009}
    for arg in sys.argv[1:]:
        m=int(arg);census(m,polynomials[m])
