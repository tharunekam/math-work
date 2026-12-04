"""Enumerate binary-turn thirteen-cycles using one rational torus parameter."""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
from sympy import Poly,QQ,symbols
x=symbols("x")
Z=Poly(0,x,domain=QQ);I=Poly(1,x,domain=QQ);T=Poly(x,x,domain=QQ)
def orbit(w):return {s[i:]+s[:i] for s in (w,w[::-1]) for i in range(13)}
def normpoly(counts):
    c={k:v for k,v in counts.items() if v}
    if not c:return Z
    lo=min(c)
    return Poly.from_dict({(k-lo,):v for k,v in c.items()},(x,),domain=QQ)
@lru_cache(None)
def powmod(k,f):
    base=T.invert(f) if k<0 else T
    ans=I;k=abs(k)
    while k:
        if k&1:ans=(ans*base).rem(f)
        base=(base*base).rem(f);k//=2
    return ans
def run():
    events=Counter();bad=[]
    for count_one in range(1,7):
     q=count_one;p=13-q
     eps=-1 if p%2 else 1;delta=-1 if eps==1 else 1
     for one_indices in combinations(range(13),q):
        w=tuple(int(i in one_indices) for i in range(13))
        if w!=min(orbit(w)):continue
        # Sign and exponent of directed diameter-star step, initially one.
        sg=1;k=0;steps=[]
        for a in w:
            steps.append((sg,k))
            if a:sg*=-delta;k-=p
            else:sg*=-eps;k+=q
        assert (sg,k)==(1,0)
        poly=Counter()
        for b,j in steps:poly[j]+=b
        F=normpoly(poly)
        assert not F.is_zero
        G=normpoly({-i:v for i,v in poly.items()})
        f0=F.gcd(G).sqf_part()
        events['words']+=1
        for f,_ in f0.factor_list()[1]:
            if f==T:continue
            angles=[eps*powmod(q,f),delta*powmod(-p,f)]
            if angles[0]==angles[1]:events['sameangle']+=1;continue
            if any(a==I.rem(f) or a==(-I).rem(f) for a in angles):events['flat']+=1;continue
            forward=[Z];backward=[Z]
            for sg,k in steps[:-1]:
                forward.append(forward[-1]+sg*powmod(k,f))
                backward.append(backward[-1]+sg*powmod(-k,f))
            if len(set(forward))<13:events['coincident']+=1;continue
            vals=set()
            for i,j in combinations(range(13),2):
                vals.add(((forward[i]-forward[j])*(backward[i]-backward[j])).rem(f))
                if len(vals)>=9:break
            if len(vals)>=9:events['nine']+=1;continue
            bad.append((w,f.as_expr(),len(vals)))
    print(dict(events),"survivors",len(bad),flush=True)
    assert not bad
    assert events["words"]==189
if __name__=='__main__':run()
