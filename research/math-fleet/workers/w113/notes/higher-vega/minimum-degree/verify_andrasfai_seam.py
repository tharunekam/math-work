"""Integer and Fraction replay of the common Andrasfai seam, density cap, and C5 edit identities."""
from fractions import Fraction as F
from itertools import product,permutations
import json
import random

def edges(i):
    n=3*i-1
    return [(u,v) for u in range(n) for v in range(u+1,n) if i<=v-u<2*i]

def energy(x,E):
    return sum(x[a]*x[b] for a,b in E)

def common_seam(i,w):
    n=len(w)
    N=sum(w)
    E=edges(i)
    rho=F(2*energy(w,E),N*N)
    mean=(1-rho)/2
    pos=F(0)
    minima=[]
    for j in range(n):
        minima.append(pos)
        D=sum(w[(j+r)%n] for r in range(i))
        pos+=F(w[j]*(2*D-w[j]),2*N*N)-F(w[j],N)*mean
    assert pos==0
    u=min(range(n),key=minima.__getitem__)
    for s in [F(1,3),F(2,5),F(1,2),F(3,5),F(2,3),F(4,5)]:
        target=N*s
        x=[F(0)]*n
        for r in range(n):
            j=(u+r)%n
            x[j]=min(w[j],target)
            target-=x[j]
        assert sum(x)==N*s and all(0<=a<=b for a,b in zip(x,w))
        assert energy(x,E)/(N*N)<=max(0,s-mean)**2/2
    return rho

def check_slack(i,s):
    n=3*i-1
    S=sum(s)
    w=[s[j]+s[(j+i)%n]+s[(j+2*i)%n] for j in range(n)]
    assert sum(w)==3*S
    assert all(sum(w[(j+r)%n] for r in range(i))==S+s[j] for j in range(n))
    rho=common_seam(i,w)
    q=sum(s[j]**2+2*s[j]*s[(j+i)%n] for j in range(n))
    assert rho==F(1,3)+F(q,9*S*S)
    if i>=3 and F(max(s),3*S)<=F(1,14):
        assert rho<=F(347,882)

def cap():
    # Extreme points of the capped slack simplex on n>=8 have four 3's and one 2 in units 1/42.
    # On the occupied runs, collapsing the separating zeros cannot lower the objective.
    # Enumerate every linear order on the resulting five-site path.
    q=max(sum(x*x for x in v)+2*sum(a*b for a,b in zip(v,v[1:])) for v in set(permutations([3,3,3,3,2])))
    assert q==106
    assert F(q,42**2)+F(1,3)==F(347,882)
    assert F(17,882)<F(347,882)**2/8<F(359977,18000000)

def c5():
    for w in product(range(6,10),repeat=5):
        N=sum(w)
        W=[F(a,N) for a in w]
        score=F(0)
        for i in range(5):
            for direction in (-1,1):
                j=(i+direction)%5
                k=(i-2*direction)%5
                part=F(1,2)-W[i]-W[k]
                assert 0<=part<=W[j]
                score+=part*W[i]
        rho=sum(2*W[j]*W[(j+1)%5] for j in range(5))
        assert score==rho-sum(a*a for a in W)<=F(1,5)
    return 4**5

if __name__=='__main__':
    rng=random.Random(113601)
    c=0
    for i in range(2,21):
        for h in range(21):
            w=[rng.randrange(0,11) for _ in range(3*i-1)]
            common_seam(i,w)
            s=[rng.randrange(1,8) for _ in w]
            check_slack(i,s)
            c+=2
    cap()
    print(json.dumps(dict(positive_or_boundary_weightings=c,simultaneous_profile_checks=6*c,
        checked_c5_templates=10*c5(),nonpentagon_andrasfai_cap=str(F(347,882)**2/8),large_alpha_cap='17/882'),sort_keys=True))
