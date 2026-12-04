"""Independent exact interpolation, free-sixth necessity, and compiled-box checks."""
import itertools,json,subprocess,sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from math import prod,gcd,isqrt
from reconstruct import data,fractions,check
D=Path(__file__).resolve().parent
def row(a,b):
    # Solve the common A and C equations for u_A,u_B from the B-coefficient
    # difference. Then interpolate F from three exact marked square values.
    S,H,P,K=data(a);S1,H1,P1,K1=data(b);d=P1-P
    if d==0 or S1==S:return None
    v=F(S1-S,d);diff=v*v*d/2;total=F(2*(H-H1),d);u=(total+diff)/2
    zz=[F((1+u*x+v*x*x)**2-1,x)for x in a]
    c=((zz[2]-zz[1])/(a[2]-a[1])-(zz[1]-zz[0])/(a[1]-a[0]))/(a[2]-a[0])
    bcoef=(zz[1]-zz[0])/(a[1]-a[0])-c*(a[1]+a[0])
    acoef=zz[0]-bcoef*a[0]-c*a[0]*a[0]
    for x in b:assert (1+(u-diff)*x+v*x*x)**2==1+acoef*x+bcoef*x*x+c*x**3
    return acoef,bcoef,c
def replay_box(N):
    cnt=Counter();seen=0
    for six in itertools.combinations(range(1,N+1),6):
        for pair in itertools.combinations(six[1:],2):
            a=(six[0],*pair);b=tuple(x for x in six if x not in a)
            z=row(a,b);seen+=1
            if z is None:continue
            A,B,C=z
            if C<6 or C.denominator!=1:continue
            cnt['C']+=1
            if A<6 or A.denominator!=1:continue
            cnt['A']+=1
            if B<11 or B.denominator!=1:continue
            cnt['B']+=1
    proc=subprocess.run([str(D/'pilot-box'),str(N)],capture_output=True,text=True,check=True)
    vv=list(map(int,proc.stderr.split()));assert [cnt[k]for k in ['C','A','B']]==vv[3:6]
    return dict(N=N,unrestricted_split_partitions=seen,interpolation_pass=dict(cnt),native=vv)
def free_witness():
    cnt=Counter()
    for five in itertools.combinations(range(1,10),5):
        for r,s in itertools.combinations(five,2):
            a=tuple(x for x in five if x not in (r,s));S,H,P,K=data(a);R=r+s;L=r*s;U=P+L*(R-S);V=(P-L*R)**2-L**2*(4*L+K)
            G=abs(U)*gcd(2*P*abs(U),abs(V)) if U else abs(V);assert G>0
            for z in range(10,23):
                d=L*z-P;q=row(a,(r,s,z))
                if q is None:continue
                elt=[v.denominator==1 for v in q]
                if elt[0] and elt[2]:
                    cnt['A_C_integral']+=1;assert G%abs(d)==0
                    if U==0:cnt['exceptional_U_zero']+=1
    return dict(cnt)
if __name__=='__main__':
    x=replay_box(13);r=free_witness()
    controls=[]
    for a,b in [((1,12,25),(2,6,20)),((3,48,80),(8,15,120))]:
        direct=row(a,b)
        assert direct==fractions(a,b)[3:]
        controls.append(dict(left=a,right=b,coefficients=list(map(str,direct)),curvature=str(fractions(a,b)[0])))
    q=dict(small_exhaustive=x,free_sixth_divisor_control=r,positive_marked_controls=controls)
    (D/'oracle.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
