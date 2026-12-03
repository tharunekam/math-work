#!/usr/bin/env python3
"""Exact certificates for LOG_MOMENT_REDUCTION.md; standard library only.

Universal statements are proved in the report. These checks independently
compare the local moment product with its finite weighted divisor definition,
compare the full logarithmic decomposition with the catalog coefficient sum,
and verify the finite rational identities used in the universal strip proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, gcd, prod
from pathlib import Path
import json

from explore_groups import (
    factor, mobius, partitions, partitions_exact, moment,
    cycle_contribution, partition_average,
)


def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,int(p**0.5)+1))]


def divisors(factors):
    ds=[(1,())]
    for p,a in factors:
        ds=[(d*p**b, fs+(((p,b),) if b else ()))
            for d,fs in ds for b in range(a+1)]
    return sorted(ds)


def mu_quotient(d,fs,e):
    if d%e:
        return 0
    out=1
    for p,a in fs:
        while e%p==0:
            e//=p
            a-=1
        if a>=2:
            return 0
        if a:
            out=-out
    assert e==1
    return out


def coefficient_pair(d,fs,n):
    plus=[1]+[0]*n
    minus=[1]+[0]*n
    for e in range(1,n+1):
        mu=mu_quotient(d,fs,e)
        for row,z in [(plus,mu),(minus,-mu)]:
            if z==1:
                for k in range(n,e-1,-1):
                    row[k]-=row[k-e]
            elif z==-1:
                for k in range(e,n+1):
                    row[k]+=row[k-e]
    return plus[n]+minus[n]


def normalized_finite_data(n):
    ps=primes(n)
    nf=dict(factor(n))
    fs=tuple((p,nf.get(p,0)+1) for p in ps)
    ds=divisors(fs)
    S=prod(Fraction(p+1,p) for p in ps)
    ram={}
    catalog=Fraction(0)
    for d,df in ds:
        cs=[0]*(n+1)
        for e in range(1,n+1):
            mu=mu_quotient(d,df,e)
            for k in range(e,n+1,e):
                cs[k]+=e*mu
        ram[d]=cs
        catalog+=Fraction(coefficient_pair(d,df,n),2*d*S)
    return ds,S,ram,catalog


def finite_moment(parts,ds,S,ram):
    return sum((Fraction(prod(ram[d][k] for k in parts),d*S) for d,_ in ds),Fraction(0))


def verify_finite_bridge(bound=14):
    count=0
    divisor_evaluations=0
    rows=[]
    for n in range(2,bound+1):
        ds,S,ram,catalog=normalized_finite_data(n)
        cycles=defaultdict(Fraction)
        ordinary=Fraction(0)
        for parts in partitions(n):
            ordinary+=partition_average(parts)[0]
            if len(parts)%2:
                continue
            local=moment(parts)
            direct=finite_moment(parts,ds,S,ram)
            assert local==direct,(n,parts,local,direct)
            count+=1
            divisor_evaluations+=len(ds)
            cycles[len(parts)]+=cycle_contribution(parts)
        assert sum(cycles.values())==catalog==ordinary,(n,catalog,ordinary,cycles)
        rows.append({'n':n,'normalized_catalog_value':str(catalog),
                     'cycle_groups':{str(r):str(v) for r,v in sorted(cycles.items())}})
    return {'indices':[2,bound],'cycle_partition_moment_identities':count,
            'individual_divisor_products':divisor_evaluations,'rows':rows}


def verify_quadratic_formula():
    rows=[]
    for k in range(1,13):
        for l in range(1,13):
            fs1,fs2=dict(factor(k)),dict(factor(l))
            expected=Fraction(1)
            for p in fs1.keys()|fs2.keys():
                a,b=fs1.get(p,0),fs2.get(p,0)
                expected*=Fraction(p**(a+1)+1,p+1) if a==b else Fraction(1,p+1)
            assert moment((k,l))==expected,(k,l)
            rows.append((k,l,str(expected)))
    return {'pair_range':[1,12],'exact_pair_checks':len(rows)}


def excess_coefficients(delta):
    sums=defaultdict(Fraction)
    rows=[]
    for excess in partitions(delta):
        nonones=tuple(a+1 for a in excess)
        s=len(nonones)
        padding=(1,) if s%2 else (1,1)
        counts=Counter(nonones)
        z=prod(k**m*factorial(m) for k,m in counts.items())
        value=moment(nonones+padding)/z
        sums[s]+=value
        rows.append({'nonone_parts':nonones,'s':s,'coefficient':str(value)})
    return sums,rows


def verify_excess_six():
    expected={1:Fraction(1,56),2:Fraction(79,1440),3:Fraction(89,12960),
              4:Fraction(5,288),5:Fraction(1,4608),6:Fraction(1,46080)}
    sums,rows=excess_coefficients(6)
    assert dict(sums)==expected
    assert Fraction(1,240)+Fraction(1,96)-Fraction(5,648)==Fraction(89,12960)
    assert Fraction(5,288)-Fraction(1,72)==Fraction(1,288)>0
    checks=[]
    for r in [4,6,8,10,20,40]:
        general=sum((b/Fraction(factorial(r-s)) for s,b in sums.items() if s<=r),Fraction(0))
        correction=Fraction(-1,72) if r==4 else Fraction(1,4320) if r==6 else Fraction(0)
        actual=sum((cycle_contribution(parts) for parts in partitions_exact(r+6,r)),Fraction(0))
        assert actual==general+correction>0,(r,actual,general,correction)
        checks.append({'r':r,'n':r+6,'Q':str(actual),'correction':str(correction)})
    seven,seven_rows=excess_coefficients(7)
    assert seven[4]==Fraction(-29,155520)
    return {'excess_six_rows':rows,'excess_six_sums':{str(s):str(b) for s,b in sorted(sums.items())},
            'sample_formula_checks':checks,
            'excess_seven_four_nonones':str(seven[4]),
            'excess_seven_four_nonone_rows':[row for row in seven_rows if row['s']==4]}


def verify_obstructions():
    assert partition_average((1,1,1))[0]==Fraction(1,2)
    assert partition_average((1,2))[0]==Fraction(-1,3)
    assert moment((1,3,3,3))==Fraction(-5,4)
    assert moment((2,2,2,4))==Fraction(-5,3)
    cross_moment=sum((moment((i,4-i,j,6-j))/Fraction(i*(4-i)*j*(6-j))
                    for i in range(1,4) for j in range(1,6)),Fraction(0))
    assert cross_moment==Fraction(-17,216)
    fourth=sum((cycle_contribution(parts) for parts in partitions_exact(10,4)),Fraction(0))
    assert fourth==Fraction(7393,181440)>0
    negative=sum((cycle_contribution(parts) for parts in partitions_exact(10,4)
                  if cycle_contribution(parts)<0),Fraction(0))
    assert negative==Fraction(-85,5184)
    H={}
    for R,n,expected in [(105,30,1),(210,33,-2)]:
        total=0
        rows=[]
        for h,hfs in divisors(factor(R)):
            inner=0
            for g,_ in divisors(factor(R//h)):
                if n%g==0:
                    inner+=coefficient_pair(h,hfs,n//g)
            signed=mobius(R//h)*inner
            total+=signed
            rows.append({'h':h,'signed_contribution':signed})
        assert total==expected
        # Independent reconstruction by the original partition definition.
        direct=0
        for parts in partitions(n):
            value,(G,quotient,L,_) = partition_average(parts)
            if G==1 and quotient==R:
                direct+=value*2*prod(p+1 for p,_ in factor(R))
        assert direct==total
        H[f'{R},{n}']={'H_coefficient':total,'mu_R':mobius(R),'rows':rows}
    return {'ordinary_partition_1_2':str(Fraction(-1,3)),
            'moment_1_3_3_3':str(Fraction(-5,4)),
            'moment_2_2_2_4':str(Fraction(-5,3)),
            'weighted_squared_log_cross_moment_4_6':str(cross_moment),
            'Q_4_10':str(fourth),'negative_subtotal_Q_4_10':str(negative),
            'lcm_gcd_group_sign_counterexamples':H}


def main():
    report={
        'status':'PASS',
        'scope':'Finite certificates for a proved mathematical reduction and strip theorem; no full nonnegativity or Lean verification claim.',
        'normalization_bridge':verify_finite_bridge(),
        'quadratic_formula':verify_quadratic_formula(),
        'excess_six_identity':verify_excess_six(),
        'obstructions':verify_obstructions(),
    }
    path=Path(__file__).with_name('certificates.json')
    path.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':'PASS','path':str(path),
                      'moment_identities':report['normalization_bridge']['cycle_partition_moment_identities'],
                      'divisor_products':report['normalization_bridge']['individual_divisor_products']},sort_keys=True))


if __name__=='__main__':
    main()
