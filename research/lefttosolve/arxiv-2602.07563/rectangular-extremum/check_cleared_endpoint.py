"""Verify the collision-free endpoint formula at real rational heights.

Includes the exactly square limit, both sides of surplus one, and all
positive rational heights at which a further maximal-population pole
collides with the endpoint, at each covered rank.
"""
from fractions import Fraction as F
from math import prod,factorial
from pathlib import Path
import hashlib,json
from check_first_two_poles import ev
here=Path(__file__).resolve().parent
def original(k,m):
    # Original triangle; solve with a live common denominator in u at
    # fixed rational m, n=k, and normalize every pivot to value one at zero.
    prev={0:[F(1)]}
    for i in range(1,k+1):
        cur={}
        for j in range(i+1):
            A=prev.get(j,[]);B=prev.get(j-1,[]);C=cur.get(j-1,[])
            v=F(0) if j==i else 1/(m-j)
            t=m*(i-j+1)/i
            p=[v*(A[h] if h<len(A) else 0)+(B[h] if h<len(B) else 0)+t*(C[h-1] if 0<h<=len(C) else 0)
               for h in range(max(len(A),len(B),1+len(C)))]
            if j<i:
                slope=m*(i-j)/((m-j)*i)
                for tab in (prev,cur):
                    for r,p0 in tab.items():tab[r]=[x-slope*y for x,y in zip(p0+[0],[0]+p0)]
            if j:del prev[j-1]
            while len(p)>1 and not p[-1]:p.pop()
            cur[j]=p
        prev=cur
    assert prev[k][0]==1
    return prev[k]
def right(k,a):
    m=k+a;d=k-2;c=F(1+a*(k-1),(k-1)*(a+1));beta=2-F(k*(a+1),1+a*(k-1))
    L=1+F(a+1,m*(k-2));u1=1+F(a,m*(k-1))
    r=F(1);su=F(0);prefix=F(0)
    for l in range(k-1):
        prefix+=r;assert prefix>0
        su+=(m-1-l)*r;r*=c*(l+beta)/(l+1)
    qplus=prod(1-L/(1+F(s*(a+b),m*(k-s-b))) for s in range(1,k) for b in range(1,k-s) if (s,b)!=(1,1))
    assert qplus>0 and su>0
    return L,(1-L/u1)*F(factorial(k),(m*k)**(k-1))*(k-1)**(k-3)*qplus*su
def run():
    rows=[]
    for k in range(3,17):
        # x=s exactly at surplus (k-s)/(s(k-1)-k).
        aa={F(0),F(1),F(2),F(3,2),F(17),F(1,2),F(1,1000),F(999,1000),F(1001,1000)}
        aa.update(F(k-s,s*(k-1)-k) for s in range(2,k) if 0<k-s)
        for a in sorted(aa):
            p=original(k,k+a);L,r=right(k,a);assert ev(p,L)==r<0
            u1=1+F(a,(k+a)*(k-1));assert ev(p,u1)>0
            rows.append([k,str(a),str(L),hashlib.sha256(str(r).encode()).hexdigest()])
        print(k,len(rows),'exact rational cleared endpoint signs and values',flush=True)
    (here/'CLEARED_ENDPOINT_CHECK.json').write_text(json.dumps({'cases':len(rows),'cases_k_surplus_L_exact_digest':rows},indent=2)+'\n')
if __name__=='__main__':run()
