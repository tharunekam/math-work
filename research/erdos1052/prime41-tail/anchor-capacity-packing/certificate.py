from fractions import Fraction as F
from functools import lru_cache
from math import prod,isqrt
K0=(3,5,7,13,127,163,1303,3301,3361,8191)
S=10**12; A=32; B=6; M=512
P=tuple(n for n in range(2,2001) if all(n%d for d in range(2,isqrt(n)+1)))
ks=tuple(k for k in range(2,M+1,2) if all(k%d for d in P if d not in (2,41)))
assert ks==(2,4,8,16,32,64,82,128,164,256,328,512)
def ceil(x):return -(-x.numerator//x.denominator)
@lru_cache(None)
def composite(p):return any(d<p and p%d==0 for d in P)
def check(extra,absent):
    K=K0+extra; R=prod(F(p+1,p) for p in K)
    assert len(set(K))==len(K) and R<2 and absent not in K
    assert all(not any(p%d==0 for d in range(2,isqrt(p)+1)) for p in K+(absent,))
    assert all(sum((p+1)%q==0 for p in K)+(q==5)<=1 for q in K)
    anchors=tuple(q for q in K if q!=5 and all((p+1)%q for p in K))
    assert all(q>M for q in anchors)
    def cost(q):return ceil(F(S,q-1))
    def generic(q):return ceil(F(2*S,q-1))
    def tail(q):return ceil(F(2*S,(M+2)*(q-1)))
    def successors(q,r):
        for k in ks:
            p=k*q-1
            if p not in K and p!=absent and r*(p+1)<2*p and not composite(p):
                yield p,r*F(p+1,p)
    def chain(q,r,d):
        if d==0:return generic(q)
        return min(generic(q),cost(q)+max([tail(q)]+[chain(p,s,d-1) for p,s in successors(q,r)]))
    def chain2(q,r):
        # Unroll the depth-two recursion independently.
        v=tail(q)
        for p,s in successors(q,r):
            w=max([tail(p)]+[generic(t) for t,_ in successors(p,s)])
            v=max(v,min(generic(p),cost(p)+w))
        return min(generic(q),cost(q)+v)
    vals=[]; count=0
    for mask in range(1<<len(anchors)):
        t=prod(q for i,q in enumerate(anchors) if mask>>i&1)
        v=[]
        for a in range(1,A+1):
            for b in range(B):
                q=2**a*41**b*t-1
                if q<=18128 or q in K or q==absent or R*(q+1)>=2*q or composite(q):continue
                c=chain(q,R*F(q+1,q),2);assert c==chain2(q,R*F(q+1,q));v.append(c);count+=1
        if mask:
            # At most one leaf, in either the box or its complement.
            vals.append(max(v+[ceil(S*max(F(4,2**(A+1)*t),F(4,2*41**B*t)))]))
        else:
            vals.append(sum(v)+ceil(4*S*(F(41,40*2**A)+F(1,40*41**(B-1)))))
    states={0:0}
    for sub in range(1,len(vals)):
        for m,v in list(states.items()):
            if not m&sub:states[m|sub]=max(states.get(m|sub,0),v+vals[sub])
    @lru_cache(None)
    def packing(m):
        if not m:return 0
        bit=m&-m; s=m; best=packing(m^bit)
        while s:
            if s&bit:best=max(best,vals[s]+packing(m^s))
            s=(s-1)&m
        return best
    assert max(states.values())==packing(len(vals)-1)
    U=vals[0]+max(states.values()); L=1-F(2**64+1,2**64)**2*R/2
    assert F(U,S)<L
    print('assume',extra,'absent',absent,'anchors',anchors,'box survivors',count,'upper',U,'lower floor',int(S*L),'gap units',int(S*L)-U)
if __name__=='__main__':
    X=(26407,131071,166783);Y=(26407,131071,262111,524287)
    check(X,524287);check(Y,524221);check(Y,671743);check(Y+(524221,671743),4194271)
    print('all four exact contradictions passed')
