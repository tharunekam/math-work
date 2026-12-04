"""Independent integer and Fraction polynomial splitting and eight-chart normalization oracle."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
import json,re,subprocess,sys
from mestre_oracle import mul,val,rsqrt
from gcd_cliques import compute
fields=['nonsingular_full_split','projective_charts','six_all_exterior','gcd_eligible','over_origin_cap','origins','six_witness_normalizations']
def oracle(n,amax):
    counts=Counter({k:0 for k in fields})
    for a in range(1,amax+1):
        t=F(-1,a)
        for xs in combinations(range(1,n+1),6):
            s=prod(a*x+1 for x in xs)
            if isqrt(s)**2!=s:continue
            poly=[1]
            for x in xs:poly=mul(poly,[-x,1])
            j=[F(0),F(0),F(poly[5],2),F(1)]
            j[1]=(poly[4]-j[2]**2)/2
            for sign in [-1,1]:
                q=j[:];q[0]=sign*rsqrt(val(poly,t))-val(j,t)
                f=[v-w for v,w in zip(mul(q,q),poly)]
                assert f[4:]==[0,0,0] and val(f,t)==0
                # Monic linear polynomial X-t.  Divide from highest degree.
                hi=f[3];mid=f[2]+t*hi;lo=f[1]+t*mid
                assert lo*t+f[0]==0
                if hi==0:continue
                d=rsqrt(mid**2-4*lo*hi)
                if not d:continue
                roots=[t,(-mid+d)/(2*hi),(-mid-d)/(2*hi)]
                if len(set(roots))!=3:continue
                assert all(val(f,r)==0 for r in roots)
                counts['nonsingular_full_split']+=1
                outcomes=compute([],set(map(F,xs)),roots=roots,minimum=6)
                for c in outcomes['charts']:
                    if c['pole']!='None' and F(c['pole']) in xs:continue
                    counts['projective_charts']+=1
                    if c['points']!=6: continue
                    counts['six_all_exterior']+=1
                    counts['gcd_eligible']+=c['distinct_gcd']
                    counts['over_origin_cap']+=len(c['unsearched_large'])
                    counts['six_witness_normalizations']+=len(c['found'])
    # This fixture has no six-exterior chart passing the necessary gcd condition.
    assert counts['gcd_eligible']==0
    return dict(counts)
expected=oracle(30,3)
s=subprocess.run([sys.argv[1],'30','1','3','rebase'],text=True,capture_output=True,check=True).stderr
observed={k:int(re.search(r'(?:^| )'+k+r'=(\d+)',s,re.M).group(1)) for k in fields}
assert observed==expected,(observed,expected)
print(json.dumps({'scope':{'x':[1,30],'anchoring_a':[1,3]},'implementation':'Exact expanded Fraction polynomial, synthetic division, rational root reconstruction, four signed pole charts through earlier independent clique routine','counters':observed},indent=2))
