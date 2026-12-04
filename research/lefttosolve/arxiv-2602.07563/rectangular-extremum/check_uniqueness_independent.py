"""Descartes on the normalized physical polynomial, without the endpoint law."""
from fractions import Fraction as F
from math import comb,gcd,lcm
from pathlib import Path
from functools import reduce
import hashlib,json
from check_first_two_poles import numerator

out=Path(__file__).resolve().parent
def signs(p,L,R):
    # (1+t)^d P((L+R t)/(1+t)), expanded directly from its Taylor
    # expansion about L: sum_j P^(j)(L)/j! [(R-L)t]^j(1+t)^(d-j).
    d=len(p)-1
    den=lcm(L.denominator,R.denominator)
    q=[c*den**(d-i) for i,c in enumerate(p)]
    A=int(L*den);B=int((R-L)*den)
    h=[sum(comb(i,j)*q[i]*A**(i-j) for i in range(j,d+1))*B**j for j in range(d+1)]
    c=[sum(h[j]*comb(d-j,v-j) for j in range(v+1)) for v in range(d+1)]
    g=reduce(gcd,c);c=[x//g for x in c]
    nz=[x>0 for x in c if x]
    return sum(x!=y for x,y in zip(nz,nz[1:])),c

def main():
    cases=[(k,k+a) for k in (3,5,8,12,16,18,20) for a in (1,2,17)]
    rows=[]
    for k,m in cases:
        a=m-k;L=1+F(a,m*(k-1));R=1+F(a+1,m*(k-2))
        p=numerator(k,m,k)
        v,c=signs(p,L,R)
        assert c[0]>0>c[-1] and v==1,(k,m,v)
        rows.append(dict(k=k,m=m,degree=len(p)-1,sign_changes=v,
            primitive_transformed_sha256=hashlib.sha256(' '.join(map(str,c)).encode()).hexdigest()))
        print(k,m,'one change',flush=True)
    (out/'UNIQUENESS_INDEPENDENT.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':main()
