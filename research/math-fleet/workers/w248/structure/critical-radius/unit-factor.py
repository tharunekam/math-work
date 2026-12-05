"""Certify the quadratic 2-adic unit factor of each reciprocal sphere polynomial."""
from pathlib import Path
from collections import Counter
import csv, sys
def valuation(x):
    return (x&-x).bit_length()-1 if x else None
def unit_factor(g,bits=40):
    d=len(g)-1
    assert [x%2 for x in g]==[1,0,1]+[0]*(d-2)
    u0,u1=1,0
    for k in range(1,bits):
        step=1<<k
        modulus=2*step
        a=b=0
        for c in g:
            a,b=(c-u0*b)%modulus,(a-u1*b)%modulus
        assert a%step==0 and b%step==0
        c,d1=a//step,b//step
        if d%2: c,d1=d1,c
        u0+=step*c
        u1+=step*d1
    mod=1<<bits
    a=b=0
    for c in g:a,b=(c-u0*b)%mod,(a-u1*b)%mod
    assert (a,b)==(0,0)
    delta=(u1*u1-4*u0)%mod
    v=valuation(delta)
    if v is None or v+3>bits:raise ValueError('increase precision')
    unit=(delta>>v)%8
    ext=('split' if unit==1 else 'unramified' if unit==5 else 'ramified') if v%2==0 else 'ramified'
    return u0,u1,v,unit,ext
def audit(inp,out):
    with open(inp,newline='') as fi,open(out,'w',newline='') as fo:
        fi=csv.reader(fi);next(fi);fo=csv.writer(fo,lineterminator='\n')
        fo.writerow('n,group_order_v2,total_distance_v2,P_minus_one,sphere_parity_exception,unit_constant_mod_2pow40,unit_linear_mod_2pow40,discriminant_v2,discriminant_odd_mod8,quadratic_algebra'.split(','))
        seen=[];types=Counter();oddroot=[]
        for row in fi:
            n,*g=map(int,row);seen.append(n);h=valuation(sum(g));s=valuation(sum(i*v for i,v in enumerate(g)));pm=sum((-1)**i*v for i,v in enumerate(g))
            standard=[x%2 for x in g]==[1,0,1]+[0]*(len(g)-3)
            if n%2 or n>=54:assert standard
            if not standard:fo.writerow([n,h,s,pm,1,'','','','','']);continue
            u0,u1,v,t,e=unit_factor(g)
            if n%2:
                types[e]+=1
                if pm==0:oddroot.append(n)
            else:
                assert pm==0 and s==1 and e=='split'
            if 2*s<h:assert e=='split'
            if 2*s==h:assert e=='unramified'
            if 2*s>h and h%2:assert e=='ramified'
            fo.writerow([n,h,s,pm,0,u0,u1,v,t,e])
        assert seen==list(range(2,1025))
        print(dict(types),'odd levels with P(-1)=0',oddroot)
if __name__=='__main__':
    audit(sys.argv[1],sys.argv[2])
