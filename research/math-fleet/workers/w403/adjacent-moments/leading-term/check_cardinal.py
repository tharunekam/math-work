"""Independent all-span recheck by the rising-factorial recurrence and individual binary digits."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent
@lru_cache(maxsize=None)
def fact(n):return factorial(n)
def add(v,d,x):
    return tuple(v[i]+(d+i)*x*v[i+1] for i in range(len(v)-1))
def bounds(d,n,v,product,h):
    remaining=len(v)-1
    low=F(v[-1]*fact(d+remaining-1),fact(d+n-1)*product)
    full=v;P=product
    for e in range(h+1,h+1+remaining):
        x=1<<e;full=add(full,d,x);P*=x
    hi=F(full[0]*fact(d-1),fact(d+n-1)*P)
    return low,hi
@lru_cache(maxsize=None)
def initial(d,n,e):
    w=1<<e;v=add((1,)*(n+1),d,w)
    return bounds(d,n,v,w,e)
def remaining_pairs(nmax):
    given=json.loads((root/f'leading-pairs-{nmax}.json').read_bytes())
    predict={(s,t,M,j) for s,t,ls in given['surviving'] for M,j in ls};actual=set();num=0
    for s in range(3,nmax+1,2):
        if s%3==1:continue
        for t in range(3,nmax+1,2):
            if s==t+2:continue
            num+=1;a=fact(s);b=fact(t+2)//2
            center=b.bit_length()-a.bit_length()
            for j in range(center-2,center+3):
                left=a<<max(j,0);right=b<<max(-j,0)
                if left>2*right or right>2*left:continue
                assert left!=right;diff=abs(left-right)
                e=1
                while (1<<e)*diff<max(left,right):
                    ls,us=initial(1,s,e);lt,ut=initial(3,t,e)
                    if ls*left<ut*right and lt*right<us*left:actual.add((s,t,1<<e,j))
                    e+=1
    assert num==given['eligible_pairs'] and actual==predict
    return sorted(actual)
def recheck(s,t,M,j):
    a=fact(s)<<max(j,0);b=(fact(t+2)//2)<<max(-j,0)
    h=M.bit_length()-1;va=add((1,)*(s+1),1,M);vb=add((1,)*(t+1),3,M)
    nodes=0;maxe=h
    def visit(e,P,Q,A,B):
        nonlocal nodes,maxe
        nodes+=1;maxe=max(maxe,e)
        # No choice at a later binary digit can change any lower bit.
        if (A[0]-B[0])%(1<<e):return
        if len(A)==len(B)==1:
            assert A[0]!=B[0] or (P<<max(-j,0))!=(Q<<max(j,0))
            return
        if len(A)==1 and A[0]<=B[0] or len(B)==1 and B[0]<=A[0]:return
        lowA,highA=bounds(1,s,A,P,e-1);lowB,highB=bounds(3,t,B,Q,e-1)
        if highA*a<lowB*b or highB*b<lowA*a:return
        assert A[0]!=B[0],('equal finite prefix',s,t,M,j,e,P,Q)
        # An empty decision can only persist up to the first differing bit.
        bit=1<<e;nextmod=2*bit
        for ca in range(1+(len(A)>1)):
            left=add(A,1,bit) if ca else A
            for cb in range(1+(len(B)>1)):
                right=add(B,3,bit) if cb else B
                if (left[0]-right[0])%nextmod:continue
                visit(e+1,P*bit if ca else P,Q*bit if cb else Q,left,right)
    visit(h+1,M,M,va,vb)
    return nodes,maxe
def run(n):
    actual=remaining_pairs(n);total=0;maxe=0
    for row in actual:
        nodes,e=recheck(*row);total+=nodes;maxe=max(maxe,e)
    out=dict(maximum_cardinality=n,candidate_cases=len(actual),binary_nodes=total,
        largest_bit_visited=maxe,full_collisions=0,unresolved_prefixes=0)
    (root/f'cardinal-independent-{n}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(out,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
