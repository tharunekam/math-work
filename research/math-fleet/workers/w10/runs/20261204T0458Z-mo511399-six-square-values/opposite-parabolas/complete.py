"""Complete two-free-mark search for equal-curvature parabolas with opposite shared signs."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
import json,sys
D0=Path(__file__).resolve().parent
@lru_cache(maxsize=50000)
def factors(n):
    ds=[1];v=n;i=2
    while i*i<=v:
        if v%i==0:
            old=ds.copy();p=1
            while v%i==0:
                v//=i;p*=i;ds.extend([d*p for d in old])
        i=3 if i==2 else i+2
    if v>1:ds.extend([d*v for d in ds.copy()])
    return [(d,n//d)for d in ds if d<n//d]
def coefficients(shared,first,second):
    r,s=shared;t,u=first;m,n=second;l=r+s;R=r*s;T=t+u;P=t*u;U=m+n;Q=m*n
    a4=U-T-4*l;b4=4*R+P-Q;D=b4*b4-16*R*P
    return 2*a4*b4+16*l*P+16*T*R,a4*a4+8*b4-16*(R+P+l*T),8*(U+T-2*l),D
def reconstruction(shared,first,second):
    r,s=shared;t,u=first;m,n=second
    A,B,C,D=coefficients(shared,first,second)
    if D<=0 or isqrt(D)**2!=D:return None
    v=F(4,isqrt(D));co=[F(x,D)for x in [A,B,C]]
    R=r*s;l=r+s;T=t+u;P=t*u;U=m+n;Q=m*n
    def f(x,sign):
        return v*((x-r)*(x-s)+F(sign*((U-T)*x+P-Q),4))
    for xs,sgn in [(shared+first,1),(shared+second,-1)]:
        for x in xs:assert f(x,sgn)**2==1+co[0]*x+co[1]*x*x+co[2]*x**3
    assert all(f(x,1)==-f(x,-1)for x in shared)
    return v,co
def run(N,explicit_quartets=None):
    stats=Counter();found=[];integer_cubics=[];maxima=Counter();maxnrow=None
    quartets=combinations(range(1,N+1),4) if explicit_quartets is None else explicit_quartets
    for four in quartets:
        for r,s in combinations(four,2):
            t,u=tuple(x for x in four if x!=r and x!=s);l=r+s;R=r*s;T=t+u;P=t*u
            stats['designated_fixed_quartets']+=1
            for a,b in factors(4*P*R):
                delta=b-a;D=delta*delta
                for sign in (-1,1):
                    Q=P+4*R+sign*(a+b)
                    if Q<=0:continue
                    stats['positive_Q_delta']+=1;maxima['Q_before_coefficient_bound']=max(maxima['Q_before_coefficient_bound'],Q)
                    if 3*D>4*(Q+1+T-2*l):continue
                    stats['Q_can_reach_C_six']+=1;maxima['Q_after_C_bound']=max(maxima['Q_after_C_bound'],Q)
                    for m,n in factors(Q):
                        if len({r,s,t,u,m,n})<6:continue
                        if explicit_quartets is None and n<=N and (t,u)>(m,n):continue
                        stats['disjoint_free_pair_completions']+=1
                        if n>maxima['n_after_C_bound']:
                            maxima['n_after_C_bound']=n;maxnrow=[r,s,t,u,m,n]
                        A,B,C,den=coefficients((r,s),(t,u),(m,n));assert den==D
                        if C<6*D or C%D:continue
                        C//=D;stats['positive_integral_C']+=1
                        if A<6*D or A%D:continue
                        A//=D;stats['positive_integral_A_C']+=1
                        if B<11*D or B%D:continue
                        B//=D;stats['three_integral_coefficients_above_minima']+=1
                        row=dict(shared=[r,s],first=[t,u],second=[m,n],delta=delta,A=A,B=B,C=C)
                        integer_cubics.append(row)
                        disc=A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C
                        if disc<=0:continue
                        stats['three_distinct_positive_real_slopes']+=1
                        if isqrt(disc)**2!=disc:continue
                        stats['square_positive_discriminant']+=1
                        for x in range(1,A//3+1):
                            if C%x or ((x-A)*x+B)*x!=C:continue
                            sq=(A-x)**2-4*(C//x)
                            if sq<=0 or isqrt(sq)**2!=sq:continue
                            y=(A-x-isqrt(sq))//2;z=A-x-y
                            if not (x<y<z and x*y*z==C and x*y+x*z+y*z==B):continue
                            roots=sorted((r,s,t,u,m,n));values=[prod(c*xx+1 for c in (x,y,z))for xx in roots]
                            assert all(isqrt(v)**2==v for v in values)
                            found.append(dict(abc=[x,y,z],xs=roots,ys=list(map(isqrt,values)),source=row));break
    return dict(fixed_four_bound=N,free_pair='positive distinct, unbounded before exact factorization',counts=dict(stats),maxima=dict(maxima),max_n_example=maxnrow,
        integer_cubics=integer_cubics,solutions=found)
if __name__=='__main__':
    n=int(sys.argv[1]);z=run(n);(D0/'result.json').write_text(json.dumps(z,indent=2)+'\n')
    print(z['counts'],z['maxima'],len(z['solutions']),flush=True)
