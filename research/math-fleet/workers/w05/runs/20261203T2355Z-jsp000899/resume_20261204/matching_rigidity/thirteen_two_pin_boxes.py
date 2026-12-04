"""Certified two-dimensional angular boxes for the final thirteen-endpoint cycle."""
from collections import Counter
from functools import lru_cache
from thirteen_two_pins import candidates
Q=2**46

def ceildiv(a,b):return -((-a)//b)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):
    s=[x*y for x in a for y in b]
    return min(s)//Q,ceildiv(max(s),Q)
def scale(a,n):return (a[0]*n,a[1]*n) if n>=0 else (a[1]*n,a[0]*n)
def div(a,n):return a[0]//n,ceildiv(a[1],n)

def arctan_recip(n):
    a,b=0,0
    for j in range(20):
        den=n**(2*j+1)*(2*j+1)
        c,d=Q//den,ceildiv(Q,den)
        if j%2:a-=d;b-=c
        else:a+=c;b+=d
    return a,b+ceildiv(Q,n**41*41)
PI=add(scale(arctan_recip(5),16),scale(arctan_recip(239),-4))
@lru_cache(None)
def trig(k,sine):
    # k is an integer in units pi/(2Q).
    x=div(scale(PI,k),2*Q);xx=mul(x,x)
    t=x if sine else (Q,Q);s=t
    for j in range(1,16):
        a=2*j+int(sine)
        t=div(mul(t,xx),a*(a-1))
        s=add(s,scale(t,-1 if j%2 else 1))
    a=32+int(sine)
    t=div(mul(t,xx),a*(a-1))
    return s[0],s[1]+t[1]

@lru_cache(None)
def aside(s):
    a=scale(trig(s,True),2)
    return mul(a,a)
def test(system,n):
    p,q,r=n;stats=Counter();bad=[]
    def visit(x,X,y,Y,depth):
        stats['cells']+=1
        z=max(0,(Q-p*X-q*Y)//r);Z=min(ceildiv(Q,3),ceildiv(Q-p*x-q*y,r))
        x=max(x,0);X=min(X,Y,Z);y=max(y,x);Y=min(Y,Z);z=max(z,y)
        if x>X or y>Y or z>Z:return
        L=[x,y,z];R=[X,Y,Z]
        def value(t):
            if isinstance(t,int):return aside(L[t])[0],aside(R[t])[1]
            a,m,c=t
            ml=sum(L[i] for i in m);mh=min(ceildiv(Q,3),sum(R[i] for i in m))
            if ml>mh:return None
            side_a=scale((trig(L[a],True)[0],trig(R[a],True)[1]),2)
            side_c=scale((trig(L[c],True)[0],trig(R[c],True)[1]),2)
            cos_turn=(trig(2*mh+R[a]+R[c],False)[0],trig(2*ml+L[a]+L[c],False)[1])
            return add(add(mul(side_a,side_a),mul(side_c,side_c)),scale(mul(mul(side_a,side_c),cos_turn),2))
        for a,b in system:
            v=value(a);w=value(b)
            if not v or not w or v[0]>w[1] or w[0]>v[1]:return
        if depth>=28:
            bad.append((x,X,y,Y));return
        if X-x>Y-y:
            m=(x+X)//2
            visit(x,m,y,Y,depth+1);visit(m,X,y,Y,depth+1)
        else:
            m=(y+Y)//2
            visit(x,X,y,m,depth+1);visit(x,X,m,Y,depth+1)
    visit(0,ceildiv(Q,13),0,ceildiv(Q,3),0)
    return stats['cells'],bad

def main():
    cases=list(candidates())
    sy={(s,n) for s,b,n in cases}
    print('rank assignments',len(cases),'systems and count triples',len(sy),flush=True)
    tot=0
    for j,(s,n) in enumerate(sorted(sy,key=str)):
        c,bad=test(s,n);tot+=c
        print(j,n,'cells',c,'undecided',len(bad),flush=True)
        assert not bad
    print('total cells',tot,'undecided',0,flush=True)
if __name__=='__main__':main()
