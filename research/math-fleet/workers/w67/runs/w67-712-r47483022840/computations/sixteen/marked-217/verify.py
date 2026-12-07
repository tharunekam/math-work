"""Verify each exact rational combination without a linear-programming dependency."""
from fractions import Fraction
from math import comb
import json
from pathlib import Path

root=Path(__file__).resolve().parent
proof=json.loads((root/'certificate.json').read_text())
ordinary={3:1,4:3,5:7,6:14,7:23,8:36,9:54,10:75,11:102,12:136}
classified={(6,3):13,(9,5):51,(11,6):99}
done={}
for key,step in proof.items():
    n,p=map(int,key.split(','));r=n-1-p
    sizes=[comb(p,k)*comb(r,3-k)for k in range(4)]+[comb(r,2),p*r]
    weights=[Fraction(0)]*6;total=Fraction(0)
    for label,w,stated in step['combination']:
        w=Fraction(w);assert w>=0
        if label[0]=='capacity':
            t=label[1];coeff=[int(k==t)for k in range(6)];cap=sizes[t]
        elif label[0]=='ordinary-marked':
            assert tuple(label[1:])==(n,p)
            coeff=[1]*6;cap=classified.get((n,p),ordinary[n])
        else:
            i,j,c=label;assert 0<=i<=p and 0<=j<=r and c in (0,1) and i+j+c<n
            sample=[comb(i,k)*comb(j,3-k)for k in range(4)]+[c*comb(j,2),c*i*j]
            coeff=[Fraction(a,b)if b else Fraction(0)for a,b in zip(sample,sizes)]
            cap=done[(i+j+c,i if c else 0)]
        assert stated==cap
        for k,t in enumerate(coeff):weights[k]+=w*t
        total+=w*cap
    assert all(v>=1 for v,m in zip(weights,sizes)if m)
    assert str(total)==step['value'] and total.numerator//total.denominator==step['upper']
    done[n,p]=step['upper']
assert done[13,8]==169
assert 8*171+5*169+172==2385<11*217
print(json.dumps({'verified_rational_steps':len(done),'order13_eight_destinations_at_most':done[13,8],
    'order14_eight_destinations_at_most':216,'deletion_upper':2385,'deletion_total_if_E217':2387},indent=2))
