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
DESCENT=HERE
PROD=HERE.parents[1]/"c/next-ratio"


def vdef(x,p):
    value=0
    power=p
    while power<=4:
        value+=max(sum((x+i)%power==0 for i in (-2,-1,0,1,2))-1,0)
        power*=p
    return value


def passes(u,v,k,m,p):
    if vdef(k*v,p)-vdef(k*u,p)!=(1 if p==3 else 2):
        return False
    if k==0:
        return 4*(v-12*u)%m==0
    def centered(z):
        return z*(z*z-1)*(z*z-4)
    return ((centered(k*v)-12*centered(k*u))//k)%m==0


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


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--gp",default="gp")
    gp=ap.parse_args().gp
    raw=(DESCENT/"arithmetic.txt").read_text().splitlines()
    data={tag:json.loads(next(s.split(" ",1)[1] for s in raw if s.startswith(tag+" "))) for tag in ("MODEL","BASIS")}
    src=HERE/"lcm.gp"
    ps=[2,3]
    levels=[7,4]
    dirs={p:directions(p,h) for p,h in zip(ps,levels)}
    prog=f"modeldata={data['MODEL']};basisdata={data['BASIS']};\n"
    prog+="".join(f"cells{p}={dd};\n" for p,dd in dirs.items())+src.read_text()
    run=subprocess.run([gp,"-fq","-s","300M"],input=prog,text=True,capture_output=True,check=True)
    assert not run.stderr,run.stderr
    rows={}
    joint=set(range(128))
    for p,h,line,name in zip(ps,levels,[l for l in run.stdout.splitlines() if l.startswith(("TWO ","THREE ","FIVE "))],["TWO ","THREE "],strict=True):
        assert line.startswith(name)
        vals=json.loads(line[len(name):])
        assert [v[0] for v in vals]==dirs[p]
        admitted=sorted(set(itertools.chain.from_iterable(v[2] for v in vals)))
        joint.intersection_update(admitted)
        stable=collections.Counter(v[1] for v in vals)
        rows[p]={"precision":p**h,"cells":len(vals),"by_stable_place_count":dict(sorted(stable.items())),
                 "admitted_separately":admitted,"admitted_jointly":sorted(joint)}
    assert [rows[p]["cells"] for p in ps]==[32,12]
    assert rows[2]["admitted_jointly"]==[3,9,23,29,35,41,55,61,65,75,85,95,97,107,117,127]
    assert rows[3]["admitted_jointly"]==[29,117]
    print(json.dumps({"places":rows},indent=2))


if __name__=="__main__":
    main()
