"""Independent exact controls for the finite and linear-algebra calculations."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
from collections import Counter,defaultdict
import json,re,subprocess,sys
D=Path(__file__).resolve().parent
def det(a):
    a=[v[:] for v in a];out=Q(1)
    for i in range(len(a)):
        p=next((j for j in range(i,len(a))if a[j][i]),None)
        if p is None:return Q(0)
        if p!=i:a[p],a[i]=a[i],a[p];out=-out
        v=a[i][i];out*=v
        for j in range(i+1,len(a)):
            s=a[j][i]/v
            a[j]=[b-s*c for b,c in zip(a[j],a[i])]
    return out
def polynomial_minors():
    rows=json.loads((D/'polynomial-section-result.json').read_bytes())['B_quadratic_cases']
    H=[Q(1),Q(3,2)]
    for n in range(1,16):H.append(((3*n+Q(3,2))*H[-1]-n*H[-2])/(n+1))
    B=[Q(1)]
    for n in range(1,17):B.append(-2*(Q(1,2)-n+1)*B[-1]/n)
    for rec in rows:
        d=rec['degree'];l=(d-1)//2
        av=H if rec['odd_roots_A']=='v' else [sum(H[j]*B[i-j]for j in range(i+1))for i in range(d+1)]
        bv=[H[i]-(H[i-1]if i else 0)for i in range(d+1)]
        rows0=[[p[i-j]for j in range(l+1)]for p in (av,bv)for i in range(l+1,d)]
        rows0.append([av[d-j]-bv[d-j]for j in range(l+1)])
        minor=det([rows0[i]for i in rec['minor_rows']]);assert minor==Q(rec['minor_determinant'])!=0
    return len(rows)
def near_oracle(limit,exe):
    pts=defaultdict(list);total=0;near=0;keys=0;inter=0;pairs=0;integral=0
    for x in range(1,limit):
        if x*(x+1)*(x+2)>limit:break
        for y in range(x+1,limit):
            if x*y*(y+1)>limit:break
            for z in range(y+1,limit//(x*y)+1):
                g=x+y+z;h=x*y+x*z+y*z;P=x*y*z;E=h*h-4*P*g
                total+=y<=4*x+1
                if 0<9*E<18*h+66*P+6*g+11:
                    assert y<=4*x+1;near+=1;pts[P].append((g,h))
    for P,v in pts.items():
        if len(v)<2:continue
        keys+=1
        mx=max(h for g,h in v)-min(h for g,h in v)
        for n in range(2,mx+1):
            C,r=divmod(n*n-1,P)
            if r or C<6:continue
            inter+=1
            for (g,h),(G,H)in combinations(v,2):
                if h==H or (h-H)%n:continue
                pairs+=1
                m1=-Q(n*(g-G),h-H)-Q(C*(h-H),4*n)
                m2=-Q(n*(g-G),h-H)+Q(C*(h-H),4*n)
                if m1.denominator==m2.denominator==1:integral+=1
    want=[limit,total,near,keys,inter,pairs,integral]
    line=subprocess.run([exe,'initial',str(limit)],capture_output=True,text=True,check=True).stderr
    got=[int(x) for x in re.findall(r'=(\d+)',line)][:7];assert got==want,(got,want)
    return want
def secant_control():
    P=60;u=[1,3,20];v=[2,5,6];n=31;C=(n*n-1)//P
    g,G=sum(u),sum(v);h,H=[sum(a*b for a,b in combinations(s,2))for s in (u,v)]
    m=-Q(n*(g-G),h-H)-Q(C*(h-H),4*n)
    M=-Q(n*(g-G),h-H)+Q(C*(h-H),4*n)
    A=2*m*n+C*h;B=m*m-C*g
    assert (A,B,C,m,M)==(398,-159,16,-15,-7)
    for s,sl in [(u,m),(v,M)]:
        for x in s:assert (sl*x+n)**2==1+x*(A+x*(B+x*C))
    return {'marked':u+v,'cubic_ascending':[1,398,-159,16],'slopes':[-15,-7],'intercept':31}
if __name__=='__main__':
    report={'independent_exact_pade_minors':polynomial_minors(),'small_product_oracle':near_oracle(10000,sys.argv[1]),'positive_six_square_construction_control':secant_control()}
    out=D/'offline-oracles.json';out.write_text(json.dumps(report,indent=2)+'\n');print(report)
