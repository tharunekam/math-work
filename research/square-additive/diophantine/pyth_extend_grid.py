"""Search marked five-column charts for the missing positive leg using every anchor."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd,isqrt
from pathlib import Path
import subprocess
from time import monotonic
from asymmetric_report import certificate

def root(x):
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    assert a*a==x.numerator and b*b==x.denominator
    return F(a,b)

def height(t):
    n,d=t.numerator,t.denominator
    hyp=isqrt(n*n+d*d);assert hyp*hyp==n*n+d*d
    odd=n if n%2 else d
    m=isqrt((hyp+odd)//2);v=isqrt((hyp-odd)//2)
    assert m*m+v*v==hyp and {m*m-v*v,2*m*v}=={n,d}
    return m

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--charts',type=Path,required=True);p.add_argument('--binary',type=Path,required=True)
    p.add_argument('--height',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();charts=json.loads(o.charts.read_bytes())['charts'];anchors=[];lines=[];expected=set()
    for chart in charts:
        cs=list(map(F,chart['five_legs']))[1:];rs=list(map(F,chart['four_legs']))[1:]
        for a in cs:
            idx=len(anchors);anchors.append((chart['id'],cs,rs,a))
            vals=[v/a for v in cs if v!=a];lines.append(' '.join(map(str,[idx,*[z for t in vals for z in (t.numerator,t.denominator)]])))
            for r in rs:
                root(a*a+r*r)
                if height(a/r)<=o.height:expected.add((idx,a/r))
    text='\n'.join(lines)+'\n';start=monotonic()
    proc=subprocess.run([o.binary.resolve(),str(o.height)],input=text,text=True,check=True,capture_output=True)
    raw=Path(str(o.out)+'.raw');raw.write_text(proc.stdout)
    found=set();ws=[];bs=[]
    for line in proc.stdout.splitlines():
        kind,*v=line.split();v=list(map(int,v))
        if kind=='block':bs.append(v);continue
        assert kind=='hit';idx,n,d=v
        gid,cs,rs,a=anchors[idx];t=F(n,d);r=a/t;assert height(t)<=o.height
        assert all(root(q*q+r*r)>=0 for q in cs)
        found.add((idx,t))
        if r not in rs:
            cert=certificate([F(0),*[z*z for z in rs],r*r],[F(0),*[z*z for z in cs]])
            print('FIVE',gid,json.dumps(cert),flush=True);ws.append(dict(gid=gid,certificate=cert))
    assert expected<=found
    result=dict(census_file=o.charts.name,census_sha256=sha256(o.charts.read_bytes()).hexdigest(),parameter_height=o.height,
                charts=len(charts),anchors=len(anchors),known_anchors_in_domain=len(expected),verified_hits=len(found),blocks=bs,
                seconds=monotonic()-start,natural_witnesses=ws,raw_sha256=sha256(raw.read_bytes()).hexdigest())
    Path(str(o.out)+'.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)

if __name__=='__main__':main()
