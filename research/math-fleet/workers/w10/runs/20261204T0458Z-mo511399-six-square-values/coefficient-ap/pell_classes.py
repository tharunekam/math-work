from fractions import Fraction as F
from math import gcd,isqrt,prod
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'elliptic-search'))
import cf_pell
from cf_residue import residue_bounded
cf_pell.bounded=residue_bounded
def generators():
    rows={}
    for target in [1,4,-8]:
        chosen=[];r,k=(1,1) if target==-8 else (1,0)
        while len(chosen)<3:
            if target==1:b=k;d=r//2
            else:b=2*k;d=r
            if b>d>0 and 4*d*d>b*b and gcd(b,d)==1 and 4*d*d-3*b*b==target:
                x=F(8*b*(4*d*d-b*b),target*target)
                assert x.denominator==1 and x>0
                abc=(b-d,b,b+d);v=prod(c*x.numerator+1 for c in abc)
                assert isqrt(v)**2==v
                chosen.append((abc,x.numerator))
            r,k=2*r+3*k,r+2*k
        rows[target]=chosen
    return rows
if __name__=='__main__':
    z=generators();models=[(tr,x)for a in z.values()for tr,x in a]
    models.append(((5,23,41),7));receipts=[]
    for abc,x in models:
        r=cf_pell.scan(*abc,10**40);assert x in r['all_positive_inputs']
        print(abc,r['all_positive_inputs'],flush=True);receipts.append(r)
    (D/'pell-chart-results.json').write_text(json.dumps(dict(xmax=str(10**40),pell_classes=z,results=receipts),indent=2)+'\n')
