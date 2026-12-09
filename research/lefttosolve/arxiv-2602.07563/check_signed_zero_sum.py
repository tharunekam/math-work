"""Compare the Vieta root sum from the original recurrence with the two-term Laplace formula."""
from fractions import Fraction as F
from pathlib import Path
from math import comb,factorial
import sys,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(next(d for d in (here/'circle-family',here.parent/'wastlund-circle-family')
    if (d/'independent_anchor_schur.py').is_file())))
from independent_anchor_schur import numerator
def run():
    rows=[]
    for k in range(2,15):
        H=sum(F(1,i) for i in range(1,k+1))
        for m,n in [(k,k),(k+1,k),(k,k+3),(k+1,k+2),(2*k+1,3*k),(17*k+2,11*k+1)]:
            p=numerator(k,m,n);actual=F(-p[-2],p[-1])
            R=F(m*n,k);pole=sum(F(k*(m-j)*(n-k+i),m*n*(i-j))
                for i in range(1,k+1) for j in range(i))
            defect=(k*(1+m+n-2*k)+(m-k)*(n-k)*H)/R
            assert actual==pole-defect
            A=comb(m,k)*comb(n,k)*factorial(k)
            ma=comb(m,k+1)*comb(n,k+1)*factorial(k+1) if m>k and n>k else 0
            mc=comb(m,k-1)*comb(n,k-1)*factorial(k-1)
            B=m-k+1;C=n-k+1;mb=mc*(B*comb(C,2)+C*comb(B,2))
            assert F(ma,A)==F((m-k)*(n-k),k+1) and F(mb,A)==F(k*(m+n-2*k),2)
            rows.append(dict(k=k,m=m,n=n,original_root_sum=str(actual),pole_sum=str(pole),
                laplace_defect=str(defect)))
    (here/'SIGNED_ZERO_SUM_CHECK.json').write_text(json.dumps(rows,indent=2)+'\n')
    print(len(rows),'exact Vieta sums and both overlap-class counts passed')
if __name__=='__main__':run()
