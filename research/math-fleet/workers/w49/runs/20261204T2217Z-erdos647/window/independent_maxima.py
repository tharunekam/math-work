"""Independently replay the wheel-class divisor maxima using a smooth/rough split."""
from bisect import bisect_right
from math import gcd, prod
import json, sys
from pathlib import Path

W=360360
P=(2,3,5,7,11,13)
# Product of the first 18 primes >= 17 is greater than 2e24.
R=(17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
def test(bound, table):
    assert prod(R)>bound
    rough=[]
    def rough_forms(pos, x, tau, cap):
        rough.append((x,tau))
        p=R[pos]; value=x
        for e in range(1,cap+1):
            value*=p
            if value>bound: break
            rough_forms(pos+1,value,tau*(e+1),e)
    rough_forms(0,1,1,bound.bit_length())
    # Pareto envelope: store smallest rough integer attaining each strict record.
    rx=[]; rt=[]
    for x,t in sorted(rough):
        if not rt or rt[-1]<t:rx.append(x);rt.append(t)
    best={};smooth_count=0
    def smooth_forms(i,x,t,w):
        nonlocal smooth_count
        if i==len(P):
            smooth_count+=1
            j=bisect_right(rx,bound//x)-1; ans=(t*rt[j],-x*rx[j])
            if ans>best.get(w,(0,0)):best[w]=ans
            return
        p=P[i]; n=x; wp=w; e=0
        while n<=bound:
            smooth_forms(i+1,n,t*(e+1),wp)
            e+=1;n*=p
            if W%(wp*p)==0: wp*=p
    smooth_forms(0,1,1,1)
    assert {int(g):(v['maximum_tau'],-v['least_attainer']) for g,v in table['rows'].items()}==best
    D=max(v[0] for v in best.values()); K=[k for k in range(1,D) if k+2<best[gcd(W,k)][0]]
    assert (len(K),K[-1])==(table['shifts_requiring_test'],table['largest_shift_requiring_test'])
    k=K[-1];m=-best[gcd(k,W)][1];n=m+k
    assert n<=bound and n%W==0 and m>0 and best[gcd(k,W)][0]>k+2
    return dict(X=bound,matched_classes=len(best),smooth_parts=smooth_count,rough_partitions=len(rough),rough_records=len(rx),possible_shifts=len(K),largest_shift=k,sharp_witness_n=n,sharp_witness_m=m,tau_m=best[gcd(k,W)][0])
if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps([test(t['endpoint_upper_inclusive'],t) for t in data['bounds']],indent=2))
