"""Exact integer Fourier coefficients after clearing the rational phase denominators."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
from math import lcm
from pathlib import Path
import json
from check_pair_sum_extraction import sites


def greedy(n):
    A=[0]
    sums={0}
    while len(A)<n:
        k=A[-1]+1
        while True:
            new=[k+a+b for a,b in combinations_with_replacement(A,2)]+[2*k+a for a in A]+[3*k]
            if len(set(new))==len(new) and sums.isdisjoint(new):
                break
            k+=1
        A.append(k)
        sums.update(new)
    return A


def check(A,H):
    diff={y-x:(x,y) for x,y in combinations(A,2)}
    small=[d for d in diff if d<=H]
    if not small:
        return None
    endpoints={x for d in small for x in diff[d]}
    def bins(s):
        ret=defaultdict(list)
        for x in endpoints:
            ret[(x-s)//(2*H)].append(x)
        return [sorted(v) for v in ret.values() if len(v)>=2]
    candidates=[bins(s) for s in (0,H)]
    groups=max(candidates,key=lambda groups:sum(y-x<=H for F in groups for x,y in combinations(F,2)))
    ns=[len(F) for F in groups]
    M=max(ns)
    S=sum(n*(n-1) for n in ns)
    assert S>=len(small) and M*M<=2*S
    D=lcm(*(M*M+(n-2)**2 for n in ns))
    re={0:-M*D}
    im={0:0}
    mean=(M*D)**2
    for F in groups:
        n=len(F)
        t=n-2
        r=M*t*(D//(M*M+t*t))
        v=M*M*(D//(M*M+t*t))
        assert t*(r*r+v*v)==M*r*D
        assert r*r+v*v<=D*D and 2*v>=D
        mean+=(r*r+v*v)*n*(n-1)
        for x,y in combinations(F,2):
            for d in (y-x,x-y):
                assert d not in re
                re[d]=r
                im[d]=v
    K=Counter()
    for x,r in re.items():
        for y,s in re.items():
            K[x+y]+=r*s+im[x]*im[y]
    assert min(K.values())>=0 and K[0]==mean
    assert all(K[d]==0 for d in diff)
    assert max(abs(k) for k,x in K.items() if x)<=4*H-2
    peak=sum(K.values())
    assert peak==sum(re.values())**2+sum(im.values())**2
    assert 4*peak>=D*D*S*S and mean<=3*D*D*S
    Q=1<<(5*H).bit_length()
    period=Counter()
    for k,v in K.items():
        period[k%Q]+=v
    assert all(period[d%Q]==0 for d in small)
    assert period[0]==mean and 0<peak<Q*mean
    gamma=Fraction(peak,Q*mean-peak)
    assert gamma>Fraction(len(small),12*Q)
    return dict(H=H,positive_gaps=len(small),bins=sorted(ns),remote=sum(diff[d][0]>3*H for d in small),
                complement_nonzero_coefficients=sum(x>0 for x in K.values()),Q=Q,
                peak_to_mean=str(Fraction(peak,mean)),flat_negative=str(-gamma))


def main():
    reports=[]
    for label,A in [('greedy18',greedy(18)),('moment17',sites(17)),('moment31',sites(31))]:
        triples=[sum(t) for t in combinations_with_replacement(A,3)]
        assert len(set(triples))==len(triples)
        samples=[]
        for H in (1,4,8,16,32,80,256,600,1000,3000,8000,20000,max(A)-min(A)):
            r=check(A,H)
            if r:
                samples.append(r)
        reports.append(dict(row=label,sites=len(A),verified_sorted_triples=len(triples),cases=samples))
    out=Path(__file__).with_name('full-gap-turan-checks.json')
    out.write_text(json.dumps(reports,indent=2)+'\n')
    print('cases',sum(len(r['cases']) for r in reports),'gap checks',
          sum(c['positive_gaps'] for r in reports for c in r['cases']))


if __name__=='__main__':
    main()
