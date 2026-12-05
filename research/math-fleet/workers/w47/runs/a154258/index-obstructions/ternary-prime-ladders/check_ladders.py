"""Replay the ternary ladder examples, finite orbit identities and proper composite witnesses."""
from math import gcd
import json
from pathlib import Path

def run():
    rows=json.loads(Path(__file__).with_name("examples.json").read_text())
    for row in rows:
        k,m=row["k"],row["m"]
        assert m==3**(k+1)
        f=[0,1]
        for _ in range(m): f.append(f[-1]+f[-2])
        u=f[m]//2
        v=(f[m-1]+f[m+1])//4
        assert 5*u*u-4*v*v==1 and gcd(u,v)==1 and gcd(5,2*u*v)==1
        if k>=2:
            assert u%109==0
            u//=109
        modulus=2*u*v
        a=int(row["CRT_residue"])
        z=int(row["odd_exception"])
        assert modulus==int(row["CRT_modulus"]) and z%modulus==a
        assert a%2==1 and (5*a+3)%u==0 and (5*a-1)%v==0
        assert z < f[m]**2 and (k==1 or 2*z>=f[m]**2 and 4*z<=3*f[m]**2)
        count=0
        for t in range(2,m):
            residual=z-f[t]**2
            if residual<0: break
            assert residual>2
            if residual%2==0: continue
            assert t%3==0
            j=t//3
            i=1
            while j%3==0:
                j//=3
                i+=1
            assert 1<=i<=k
            cofactor=5*f[3**i]**2-(3 if t%2==0 else 1)
            if i==2 and t%2==0: cofactor//=109
            divisor=gcd(cofactor,residual)
            assert 1<divisor<residual
            count+=1
        assert count==row["odd_residuals_with_divisor"]
        print(k,m,"index levels checked; digits",len(str(z)),"odd residuals",count)
    for i,p in [(1,17),(2,53),(2,109)]:
        d=3**i
        fib=[0,1]
        for _ in range(12*d): fib.append((fib[-1]+fib[-2])%p)
        for j in range(2*d):
            assert ((5*fib[6*j]**2+3)%p==0) == (j % d in (d//3,2*d//3))
    print("All exact divisibility, CRT, positivity, and early ternary orbit checks passed.")

if __name__=="__main__": run()
