"""Verify the local LCM filters directly on projective center directions and square quotients."""
import argparse
import collections
import hashlib
import itertools
import json
import subprocess
from fractions import Fraction
from math import isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent
DESCENT=HERE.parent/"ratio3"
PROD=HERE.parents[1]/"c/next-ratio"


def vdef(x,p):
    value=0
    power=p
    while power<=4:
        value+=max(sum((x+i)%power==0 for i in (-2,-1,0,1,2))-1,0)
        power*=p
    return value


def passes(u,v,k,m,p):
    if vdef(k*v,p)-vdef(k*u,p)!=(1 if p==3 else 0):
        return False
    if k==0:
        return 4*(v-3*u)%m==0
    def centered(z):
        return z*(z*z-1)*(z*z-4)
    return ((centered(k*v)-3*centered(k*u))//k)%m==0


def directions(p,h):
    mod=p**h
    out=[]
    for t in range(mod):
        if any(passes(1,t,k,mod,p) for k in range(mod)):
            out.append([0,t])
    for u in range(0,mod,p):
        if any(passes(u,1,k,mod,p) for k in range(mod)):
            out.append([1,u])
    return out


def check_scales(t):
    a=t**5-3
    b=-5*(t**3-3)
    c=4*(t-3)
    disc=b*b-4*a*c
    assert disc>0
    q=Fraction(isqrt(disc.numerator),isqrt(disc.denominator))
    assert q*q==disc
    vals=sorted([(-b+q)/(2*a),(-b-q)/(2*a)])
    assert all(a*s*s+b*s+c==0 for s in vals)
    assert all(s.denominator!=1 or s<=4 or isqrt(s.numerator)**2!=s for s in vals)
    return [str(s) for s in vals]


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--gp",default="gp")
    gp=ap.parse_args().gp
    raw=(DESCENT/"local.txt").read_text().splitlines()
    data={tag:json.loads(next(s.split(" ",1)[1] for s in raw if s.startswith(tag+" "))) for tag in ("MODEL","BASIS")}
    src=HERE/"lcm_cells.gp"
    ps=[2,3,5]
    levels=[7,4,2]
    dirs={p:directions(p,h) for p,h in zip(ps,levels)}
    prog=f"modeldata={data['MODEL']};basisdata={data['BASIS']};\n"
    prog+="".join(f"cells{p}={dd};\n" for p,dd in dirs.items())+src.read_text()
    run=subprocess.run([gp,"-fq","-s","300M"],input=prog,text=True,capture_output=True,check=True)
    assert not run.stderr,run.stderr
    rows={}
    joint=set(range(128))
    for p,h,line,name in zip(ps,levels,[l for l in run.stdout.splitlines() if l.startswith(("TWO ","THREE ","FIVE "))],["TWO ","THREE ","FIVE "],strict=True):
        assert line.startswith(name)
        vals=json.loads(line[len(name):])
        assert [v[0] for v in vals]==dirs[p]
        admitted=sorted(set(itertools.chain.from_iterable(v[2] for v in vals)))
        joint.intersection_update(admitted)
        stable=collections.Counter(v[1] for v in vals)
        rows[p]={"precision":p**h,"cells":len(vals),"by_stable_place_count":dict(sorted(stable.items())),
                 "admitted_separately":admitted,"admitted_jointly":sorted(joint)}
    assert [rows[p]["cells"] for p in ps]==[28,12,28]
    assert rows[2]["admitted_jointly"]==[4,8,26,96,114,126]
    assert rows[3]["admitted_jointly"]==rows[5]["admitted_jointly"]==[8]
    srcrows=[json.loads(s[6:]) for s in (PROD/"survey.txt").read_text().splitlines() if s.startswith("LOCAL [1, 3,")]
    for _,_,p,h,n,ad in srcrows:
        assert rows[p]["precision"]==p**h and rows[p]["cells"]==n and rows[p]["admitted_jointly"]==ad
    checks=[Fraction(3),Fraction(-7,3),Fraction(11,9)]
    files=[Path(__file__),src,DESCENT/"local.txt",DESCENT/"DESCENT_SHA256SUMS",PROD/"survey.txt"]
    print(json.dumps({"inputs":{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files},
                      "places":rows,"center_squares":{str(t):check_scales(t) for t in checks}},indent=2))


if __name__=="__main__":
    main()
