"""Enumerate independent rational rows on square-mean triangles via an integer gap."""
import argparse
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt,lcm
from pathlib import Path
import hashlib,json,subprocess

def square(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('triangles',type=Path);p.add_argument('engine',type=Path);p.add_argument('limit',type=int);p.add_argument('output',type=Path)
    p.add_argument('--lower',type=int,default=1)
    args=p.parse_args();assert 1<=args.lower<=args.limit
    source=args.triangles.read_bytes();charts=[];rows=[]
    for line in source.splitlines():
        a,b,c,d=map(int,line.split());s=lcm(b,d)
        z=tuple(sorted((a*(s//b),c*(s//d),s)));choices=[]
        for i,j in combinations(range(3),2):
            k=3-i-j;g=gcd(z[i],z[j]);base=F(2*z[i]**2,g*g)
            gap=F(2*z[j]**2,g*g)-base;third=F(2*z[k]**2,g*g)-base
            assert gap.denominator==1 and isqrt(third.denominator)**2==third.denominator
            if gap*args.limit**2<2**64 and abs(third.numerator)<2**63 and isqrt(third.denominator)<2**31:
                choices.append((int(gap),i,j,g,third))
        if not choices:continue
        D,i,j,g,t=min(choices);id=len(charts)
        charts.append(dict(z=z,i=i,j=j,scale=g,D=D,third=str(t),points=set()))
        rows.append(f'{id} {D} {t.numerator} {isqrt(t.denominator)} 0 1 {D} 1')
    res=subprocess.run([str(args.engine.resolve()),str(args.lower),str(args.limit)],input='\n'.join(rows)+'\n',capture_output=True,text=True,check=True)
    cases=passed=hits=0
    for line in res.stdout.splitlines():
        fields=line.split()
        if fields[0]=='hit':
            id,n,q=map(int,fields[1:]);h=charts[id];z=h['z'];x=F(n*h['scale'],q)**2-2*z[h['i']]**2
            assert all(square(x+2*w*w) for w in z)
            h['points'].add(x)
        elif fields[0]=='group':
            _,_,_,_,a,b,c=fields;cases+=int(a);passed+=int(b);hits+=int(c)
        else:raise ValueError(line)
    for h in charts:
        h['points']=list(map(str,sorted(h['points'])))
    d=dict(seed_sha256=hashlib.sha256(source).hexdigest(),denominator_limit=args.limit,denominator_lower=args.lower,charts=charts,
           native_candidates=cases,after_modular_filters=passed,exact_chart_hits=hits,output_sha256=hashlib.sha256(res.stdout.encode()).hexdigest())
    args.output.write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(len(charts),cases,passed,hits,sum(len(h['points']) for h in charts))
if __name__=='__main__':main()
