"""Detect explicit finite covering systems of prime divisors for whole integral families."""
import argparse,csv,json
from math import gcd,isqrt
from functools import lru_cache
from pathlib import Path
from sympy import n_order,primerange

@lru_cache(maxsize=250000)
def order(m):
    return int(n_order(10,m))

def local_class(c,d,l,u,p,cyc):
    m=p
    t=d
    while t%p==0:
        m*=p
        t//=p
    o=order(m)
    h=o//gcd(o,u)
    if cyc%h: return None
    v=(10*c*pow(10,l,m))%m
    if gcd(v,m)!=1: return None
    target=(-pow(v,-1,m))%m
    if pow(target,h,m)!=1:return None
    generator=pow(10,u,m)
    width=isqrt(h)+1
    baby={}
    v=1
    for i in range(min(width,h)):
        baby[v]=i
        v=v*generator%m
    back=pow(pow(generator,width,m),-1,m)
    z=target
    for j in range((h+width-1)//width):
        i=baby.get(z)
        if i is not None and j*width+i<h:
            r=j*width+i
            assert (10*c*pow(10,l+u*r,m)+1)%m==0 and pow(10,u*h,m)==1
            return [int(p),r,h]
        z=z*back%m
    return None

def main():
    ap=argparse.ArgumentParser();ap.add_argument('families',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--modulus',type=int,default=2520);ap.add_argument('--primes',type=int,default=10000)
    a=ap.parse_args();cyc=a.modulus;ps=[p for p in primerange(3,a.primes+1) if p!=5]
    single=combined=open_count=0
    with a.output.open('w',buffering=1) as out:
        for row in csv.DictReader(a.families.open()):
            f,c,l,u=map(int,[row['F'],row['C'],row['first_length'],row['period']]);d=f-10
            assert 10**min(l,12)>a.primes*10
            first=None
            for p in ps:
                if u%order(p)==0:
                    entry=local_class(c,d,l,u,p,1)
                    if entry:
                        first=entry;break
            if first:
                single+=1;print(json.dumps([f,[first]],separators=(',',':')),file=out);continue
            candidate=[]
            for p in ps:
                h=order(p)//gcd(order(p),u)
                if cyc%h:continue
                entry=local_class(c,d,l,u,p,cyc)
                if entry:candidate.append(entry)
            covered=bytearray(cyc);used=[]
            for p,r,h in sorted(candidate,key=lambda z:(z[2],z[0])):
                if all(covered[t] for t in range(r,cyc,h)):continue
                used.append([p,r,h])
                for t in range(r,cyc,h):covered[t]=1
                if sum(covered)==cyc:break
            if all(covered):
                combined+=1;print(json.dumps([f,used],separators=(',',':')),file=out)
            else:open_count+=1
    print(json.dumps({'single_prime_global_exclusions':single,'multi_prime_global_exclusions':combined,'surviving_families':open_count,'cover_modulus':cyc,'prime_cutoff':a.primes},sort_keys=True))
if __name__=='__main__':main()
