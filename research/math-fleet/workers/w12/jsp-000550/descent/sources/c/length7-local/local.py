"""Exact residue, Hensel, CRT and complete overlapping-control certificates."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import hashlib
from itertools import product
import json
from math import gcd,lcm,prod

ROOTS=tuple(range(-3,4))
SMALL=((2,4),(3,3),(5,5))
def F(x):
    return prod(x-z for z in ROOTS)
def D(i):
    return prod(i-k for k in ROOTS if k!=i)
def defect(x):
    return (4 if x%4==0 else 8 if x%4==2 else 16)*(9 if x%3==0 else 3)*(5 if x%5 in (2,3) else 1)
def v(n,p):
    assert n
    e=0
    while n%p==0:e+=1;n//=p
    return e
def mod(q,m):
    q=Q(q)
    return q.numerator*pow(q.denominator,-1,m)%m
def residue_root(h,m):
    return min((i for i in ROOTS if (i-h)%m==0),key=lambda i:(abs(i),i))

@cache
def branch(p,i,j,a,b,digits):
    N=4
    M=p**digits
    c=Q(b*D(i),a*D(j))
    assert v(c.numerator,p)==v(c.denominator,p)==0
    def phi(k,u,m):
        return u*prod(1+mod(Q(p**N,k-z),m)*u for z in ROOTS if k!=z)%m
    target=mod(c,M)*phi(i,1,M)%M
    t=target%p
    for h in range(1,digits):
        m=p**(h+1)
        t=(t+target-phi(j,t,m))%m
        assert phi(j,t,m)==target%m
    assert t%p and phi(j,t,M)==target
    x,y=i+p**N,j+p**N*t
    order=N+digits+v(a*D(j),p)
    assert F(x)*b%(p**order)==F(y)*a%(p**order)
    assert max(v(x-k,p) for k in ROOTS)==max(v(y-k,p) for k in ROOTS)==N
    return x,y,p**(N+digits),order

def crt(values):
    r,M=0,1
    for s,m in values:
        r+=M*((s-r)*pow(M,-1,m)%m)
        M*=m
    assert 0<=r<M
    return r,M

def main():
    for x in range(4,424):
        assert F(x)//lcm(*(x-k for k in ROOTS))==defect(x)
    counts=Counter()
    records=hashlib.sha256()
    public={}
    for xmod,ymod in product(range(60),repeat=2):
        ratio=Q(defect(ymod),defect(xmod))
        if ratio<=1:continue
        a,b=ratio.denominator,ratio.numerator
        key=f'{b}/{a}'
        samples=[]
        for p,m in SMALL:
            i,j=residue_root(xmod,m),residue_root(ymod,m)
            xp,yp,pm,order=branch(p,i,j,a,b,8)
            assert xp%m==xmod%m and yp%m==ymod%m
            samples.append((p,i,j,xp,yp,pm,order))
        xx,M=crt([(s[3],s[5]) for s in samples])
        yy,_=crt([(s[4],s[5]) for s in samples])
        if xx<4:xx+=M
        if yy<xx+7:yy+=((xx+7-yy+M-1)//M)*M
        assert xx%60==xmod and yy%60==ymod and yy>=xx+7
        for p,i,j,xp,yp,pm,order in samples:
            assert (a*F(yy)-b*F(xx))%(p**order)==0
            assert max(v(xx-k,p) for k in ROOTS)==max(v(yy-k,p) for k in ROOTS)==4
        records.update((repr((a,b,xmod,ymod,xx,yy,samples))+'\n').encode())
        counts[key]+=1
        if key not in public:
            extras=[branch(p,0,0,a,b,8) for p in (7,11,13,17,19,23,29,31)]
            public[key]={'a':a,'b':b,'residues_mod60':[xmod,ymod],
                         'crt_centers':[xx,yy],'hensel_orders_2_3_5':[s[6] for s in samples],
                         'other_sample_primes_tested':len(extras),'common_grid_pairs':[],'positive_overlaps':[]}
    assert len(counts)==22
    for key,row in public.items():
        a,b=row['a'],row['b']
        row['residue_pair_count']=counts[key]
        row['common_grid_pairs']=[[i,j] for i,j in product(ROOTS,repeat=2)
                                  if a*abs(D(j))==b*abs(D(i))]
    # At x>=256 and gap<=6, every individual factor ratio is at most 259/253.
    assert Q(259,253)**7<Q(6,5)
    for x in range(4,256):
        for g in range(1,7):
            y=x+g
            ell=lcm(*(x-z for z in ROOTS))
            if ell==lcm(*(y-z for z in ROOTS)):
                r=Q(F(y),F(x));assert r==Q(defect(y),defect(x))
                public[f'{r.numerator}/{r.denominator}']['positive_overlaps'].append([x,y,ell])
    return {'length':7,'coordinate':'x=n+4','defect_distribution':dict(sorted(Counter(defect(x) for x in range(60)).items())),
            'accepted_ordered_mod60_pairs':sum(counts.values()),'checked_lift_digits':8,
            'all_crt_witnesses_sha256':records.hexdigest(),
            'ratios_with_an_exact_positive_overlap':sum(bool(v['positive_overlaps']) for v in public.values()),
            'ratios_with_a_single_grid_jet_at_2_3_5':sum(bool(v['common_grid_pairs']) for v in public.values()),
            'rows':sorted(public.values(),key=lambda d:Q(d['b'],d['a']))}
if __name__=='__main__':
    print(json.dumps(main(),indent=2))
