"""Exact seven-anchor trigonometric test on one unary (6,7) diameter word."""
from functools import lru_cache
from itertools import combinations, product
import sympy as sp
from sympy.polys.rings import ring

R,T=ring('T',sp.ZZ)
E=1-T*T
SMALL=(0,6,1,7,2,8)
LARGE=(9,3,10,4,11,5,12)
RANKS=('112335465788112435468888132435778888112335465788112435467788132435467788'
       '112334455677112334455677122334455677112334455677112334455688112334457788122334467788')
C=[R.one,-T]
S=[R.zero,R.one]
for _ in range(2,7):
    C.append(-2*T*C[-1]-C[-2])
    S.append(-2*T*S[-1]-S[-2])
P=[(1-C[m]).exquo(1+T) for m in range(1,7)]


def rank(ranks,a,b):
    d=(b-a)%13
    if d>6:
        a,d=b,13-d
    idx=2*(6*a+d-1)
    return tuple(map(int,ranks[idx:idx+2]))


@lru_cache(None)
def allowed(f):
    if f in (T-1,13*T-12,8*T**3-6*T-1):
        return False
    return sp.Poly(f.as_expr()).count_roots(sp.Rational(12,13),1)>0


def factors(p):
    return {f for f,mult in p.factor_list()[1] if allowed(f)}


@lru_cache(None)
def placement(i,j,k,q0_minus_q1,q0_minus_q2):
    a,b=C[j]-C[i],S[j]-S[i]
    c,d=C[k]-C[i],S[k]-S[i]
    h=a*d-b*c
    u=(1+T)*(q0_minus_q1*d-q0_minus_q2*b)
    v=(1+T)*(a*q0_minus_q2-c*q0_minus_q1)
    common=E*(h*h+u*u)+v*v
    numerators=tuple(common-2*h*E*(u*cj+v*sj) for cj,sj in zip(C,S))
    denominator=2*(1+T)*E*h*h
    circle=common-2*E*h*h
    return h,numerators,denominator,circle


def pin_branches(ranks,large,pin,known):
    missing=[j for j in range(1,9) if j not in known]
    assert len(missing)==2
    intervals=[rank(ranks,i,pin) for i in large]
    result=[]
    for labels in product(*(range(l,h+1) for l,h in intervals)):
        groups=[[i for i,j in enumerate(labels) if j in known]]
        groups.extend([i for i,j in enumerate(labels) if j==u] for u in missing)
        group=next(g for g in groups if len(g)>=3)
        i,j,k=group[:3]
        q0=known.get(labels[i],R.zero)
        h,nums,den,circle=placement(i,j,k,q0-known.get(labels[j],R.zero),
                                   q0-known.get(labels[k],R.zero))
        gcd=R.zero
        prior={}
        for label,num in zip(labels,nums):
            if label in known:
                p=num-den*known[label]
            elif label in prior:
                p=num-prior[label]
            else:
                prior[label]=num
                continue
            if p:
                gcd=gcd.gcd(p)
                if gcd==R.one:
                    break
        if gcd==R.one:
            continue
        if not gcd:
            result.append((None,circle))
            continue
        # h cannot vanish in a realization: our three distinct anchors on one
        # circle are noncollinear. Strip these extraneous projection factors.
        while True:
            bad=gcd.gcd(h)
            if bad.degree()<=0:
                break
            gcd=gcd.exquo(bad)
        fs=factors(gcd)
        if fs:
            result.append((fs,circle))
    return result


def verify(ranks,small,large,pins):
    assert len(ranks)==156 and len(set(small+large))==13
    ranges=[]
    for m in range(1,7):
        pairs=[rank(ranks,path[i],path[i+m])
               for path in (small,large) for i in range(len(path)-m)]
        ranges.append(range(max(l for l,h in pairs),1+min(h for l,h in pairs)))
    print('internal step-rank ranges',[(min(z),max(z)) for z in ranges])
    for asg in product(*ranges):
        if len(set(asg))!=6:
            conflict=next((i,j) for i,j in combinations(range(6),2) if asg[i]==asg[j])
            assert not factors(P[conflict[0]]-P[conflict[1]])
            continue
        known=dict(zip(asg,P))
        branches={pin:pin_branches(ranks,large,pin,known) for pin in pins}
        possible=None
        for ss in branches.values():
            if any(f is None for f,c in ss):
                continue
            fs=set().union(*(f for f,c in ss))
            possible=fs if possible is None else possible & fs
        assert possible is not None
        forced=[]
        for f in sorted(possible,key=lambda g:(g.degree(),str(g))):
            on=[pin for pin,ss in branches.items()
                if all(c.rem(f)==0 for fs,c in ss if fs is None or f in fs)]
            assert len(on)>=3
            forced.append((f.degree(),on))
        print('ranks',asg,'finite factors and circle pins',forced,flush=True)


if __name__=='__main__':
    verify(RANKS,SMALL,LARGE,(6,2,0,7))
