"""Count isolated geometric critical points using binary polynomial factorizations."""
import argparse
import csv
from pathlib import Path
from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_factor


def mul(a,b,p):
    c=0
    while b:
        if b&1:c^=a
        a<<=1
        if a.bit_length()>=p.bit_length():a^=p
        b>>=1
    return c


def power(a,n,p):
    z=1
    while n:
        if n&1:z=mul(z,a,p)
        a=mul(a,a,p);n//=2
    return z


def minpoly(x,p):
    coefficients=[1];y=x
    while True:
        next_coefficients=[0]*(len(coefficients)+1)
        for i,c in enumerate(coefficients):
            next_coefficients[i]^=mul(c,y,p)
            next_coefficients[i+1]^=c
        coefficients=next_coefficients
        y=mul(y,y,p)
        if y==x:break
    assert all(c in [0,1] for c in coefficients)
    return sum(v<<i for i,v in enumerate(coefficients))


def isolate(r):
    multiplicities={}
    _,factors=gf_factor([1]+[0]*(r-1)+[1],2,ZZ)
    for coeff,power_count in factors:
        assert power_count==1
        g=sum(int(v)<<i for i,v in enumerate(reversed(coeff)))
        if g==3:continue
        value=power(3,r,g)       # (1+alpha)^r in F2[alpha]/g
        mp=minpoly(value,g); d=mp.bit_length()-1; t=g.bit_length()-1
        assert t%d==0
        multiplicities[mp]=multiplicities.get(mp,0)+t//d
    assert all(c%2==0 for c in multiplicities.values())
    assert sum((mp.bit_length()-1)*c for mp,c in multiplicities.items())==r-1
    return sum(mp.bit_length()-1 for mp,c in multiplicities.items() if c==2)


def inverse_frobenius(r):
    v=2%r
    while v!=1:
        if v==r-1:return True
        v=2*v%r
    return False


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=127);ap.add_argument('--csv',type=Path)
    opts=ap.parse_args();rows=[]
    for r in range(5,opts.limit+1,2):
        u=isolate(r);inv=inverse_frobenius(r); passed=4*u>=r
        if inv:assert u==(r-1)//2
        rows.append((r,u,(r-1)//2,int(inv),int(passed)))
    if opts.csv:
        with opts.csv.open('w',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(['odd_part','isolated_critical_points','total_finite_critical_points','inverting_frobenius','integer_exclusion_passes'])
            writer.writerows(rows)
    print(f'{len(rows)} odd parts; {sum(i[4] for i in rows)} pass; {sum(i[3] for i in rows)} have inverting Frobenius; '
          f'{sum(i[4] and not i[3] for i in rows)} additional odd parts pass the exact multiplicity test.')
    print('Unresolved by this criterion:',[i[0] for i in rows if not i[4]])
if __name__=='__main__':
    main()
