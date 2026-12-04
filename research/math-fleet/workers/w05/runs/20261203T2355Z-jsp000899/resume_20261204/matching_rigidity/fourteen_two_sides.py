"""Outward integer-interval certificate for two observed side lengths at m=14."""
from itertools import combinations,product
from math import isqrt

SCALE=10**28
ZERO=(0,0)
ONE=(SCALE,SCALE)
TWO=(2*SCALE,2*SCALE)
CZ=(ZERO,ZERO); UNIT=(ONE,ZERO)

def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sub(x,y):return add(x,neg(y))
def mul(x,y):
    p=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1])
    return min(p)//SCALE,-((-max(p))//SCALE)
def div(x,y):
    assert y[0]>0
    inv=(SCALE*SCALE//y[1],-((-SCALE*SCALE)//y[0]))
    return mul(x,inv)
def sqrt_iv(x):
    assert x[0]>=0
    return isqrt(x[0]*SCALE),isqrt(x[1]*SCALE)+1
def sq(x):
    if x[0]>=0 or x[1]<=0:return mul(x,x)
    return 0,mul(x,x)[1]
def half(x):return x[0]//2,-((-x[1])//2)
def ca(x,y):return add(x[0],y[0]),add(x[1],y[1])
def cs(x,y):return sub(x[0],y[0]),sub(x[1],y[1])
def cm(x,y):return sub(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0]))
def scale(x,a):return mul(x[0],a),mul(x[1],a)
def cpow(x,k):
    z=UNIT
    for _ in range(k):z=cm(z,x)
    return z
def half_angle_of_side(x):
    s=half(x)
    return sqrt_iv(sub(ONE,sq(s))),s
def shapes(case,t):
    h=add(ONE,sq(t))
    a=div(mul(TWO,t),sqrt_iv(h))
    cosine=div(sub(ONE,sq(t)),h)
    sine=div(mul(TWO,t),h)
    if case==0:
        b=mul(a,sqrt_iv(mul(TWO,cosine))); ex=(a,a); eq=(b,b)
    elif case==1:
        b=mul(mul(TWO,a),cosine); ex=(a,a);eq=(a,b)
    else:
        b=div(mul(TWO,sine),sqrt_iv(sub((5*SCALE,5*SCALE),mul((4*SCALE,4*SCALE),cosine))))
        ex=(a,b);eq=(b,b)
    h_ex=cm(half_angle_of_side(ex[0]),half_angle_of_side(ex[1]))
    u=half(add(*eq))
    h_eq=sqrt_iv(sub(ONE,sq(u))),u
    return ex,eq,h_ex,h_eq
def angle_sign(case,s,t):
    _,_,he,hq=shapes(case,t)
    return cm(cpow(he,s),cpow(hq,7-s))[0]
def isolate(case,s):
    lo=0;hi=SCALE//8
    assert angle_sign(case,s,(lo,lo))[0]>0 and angle_sign(case,s,(hi,hi))[1]<0
    # A point interval giving an uncertain sign is never used to cut the bracket.
    for _ in range(57):
        mid=(lo+hi)//2
        bound=angle_sign(case,s,(mid,mid))
        if bound[0]>0:lo=mid
        elif bound[1]<0:hi=mid
        else:
            m=(lo+mid)//2
            l=angle_sign(case,s,(m,m))
            assert l[0]>0
            lo=m
    return lo,hi
def regular_grid(case,s,flags,indices):
    # Only these two cases require exact order-m grid recognition.
    assert case==1 and s in (4,6)
    from sympy import Poly,QQ,cyclotomic_poly,symbols
    m=21-s; x=symbols("x");modulus=Poly(cyclotomic_poly(2*m,x),x,domain=QQ)
    def power(j):return Poly(x**(j%(2*m)),x,domain=QQ).rem(modulus)
    one=power(0);q=power(1);start=one-one;turn=0;sites=[]
    steps=[[q*(one-q),(one+q*q)*(one-q)],[one-q,q*(one-q)]]
    for typ,i in zip(flags,indices):
        direction=power(turn)
        sites.extend([start,(start+direction).rem(modulus)])
        start=(start+direction*steps[typ][i]).rem(modulus)
        turn+=2 if typ else 3
    grid={one-power(2*j) for j in range(m)}
    return any(all((p*(one+power(sign))).rem(modulus) in grid for p in sites) for sign in (-1,1))

def evaluate(case,s):
    t=isolate(case,s)
    ex,eq,h_ex,h_eq=shapes(case,t)
    u_ex=cm(h_ex,h_ex);u_eq=cm(h_eq,h_eq)
    choices=[[],[]]
    for x,y in dict.fromkeys((eq,eq[::-1])):
        choices[0].append(scale(cs(UNIT,u_eq),div(x,add(x,y))))
    for x,y in dict.fromkeys((ex,ex[::-1])):
        hx=half_angle_of_side(x);hy=half_angle_of_side(y)
        base=cs(UNIT,cm(hx,hx))
        choices[1].extend((base,cm(base,cm(hy,hy))))
    rotations={(i,j):cm(cpow(u_ex,j),cpow(u_eq,i-j)) for i in range(7) for j in range(i+1)}
    increments={(i,j,b):[cm(rotations[i,j],step) for step in choices[b]] for i in range(7) for j in range(i+1) for b in (0,1)}
    tested=0;closed=0;grid_count=0;min_dist=100
    for marked in combinations(range(7),s):
        flags=[int(i in marked) for i in range(7)]
        states=[(i,sum(flags[:i]),flags[i]) for i in range(7)]
        for word in product(*(increments[state] for state in states)):
            tested+=1
            px0=sum(d[0][0] for d in word);px1=sum(d[0][1] for d in word)
            py0=sum(d[1][0] for d in word);py1=sum(d[1][1] for d in word)
            if not px0<=SCALE<=px1 or not py0<=0<=py1:continue
            closed+=1
            p=CZ;sites=[]
            for (i,j,b),step in zip(states,word):
                sites.extend((p,ca(p,rotations[i,j])))
                p=ca(p,step)
            lengths=[]
            for a,b in combinations(sites,2):
                dx,dy=cs(a,b)
                lengths.append(add(sq(dx),sq(dy)))
            n=0;prev=0
            for low,high in sorted(lengths,key=lambda ab:ab[1]):
                if low>prev:
                    n+=1;prev=high
            min_dist=min(min_dist,n)
            if n<9:
                indices=[increments[state].index(step) for state,step in zip(states,word)]
                assert regular_grid(case,s,flags,indices),(case,s,n)
                grid_count+=1
    print(case,s,tested,closed,min_dist if closed else '-',grid_count,flush=True)
if __name__=='__main__':
    for c in range(3):
        for s in range(1,7):evaluate(c,s)
