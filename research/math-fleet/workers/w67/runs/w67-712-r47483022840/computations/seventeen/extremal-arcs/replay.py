"""Replay the sharp 96-arc boundary and the one-parameter polynomial certificate."""
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
import sys

HERE=Path(__file__).resolve().parent

def polynomial(row):
    k,tail,b,c,d=row
    value=((5*k+b)*k+c)*k+d
    slope=(15*k+2*b)*k+c
    quad=15*k+b
    if tail:
        a=(3*value,slope,quad,15)
    else:
        a=(3*value,3*value+slope,3*value+2*slope+quad,3*(value+slope+quad+5))
    def bernstein(ctrl,depth=0):
        x,y,z,w=ctrl
        if min(ctrl)>=0:return depth
        if min(x,w)<0:raise ValueError('negative endpoint')
        if depth==24:
            # A rational double zero can prevent dyadic separation. Factor the
            # original cubic exactly and verify its remaining linear factor.
            disc=b*b-15*c
            assert disc>=0
            root=isqrt(disc)
            assert root*root==disc
            s=Fraction(-b+root,15)
            assert ((5*s+b)*s+c)*s+d==0
            assert c==-2*b*s-15*s*s and d==(b+10*s)*s*s
            assert 5*k+b+10*s>=0
            return depth
        mid=x+3*y+3*z+w
        return max(bernstein((8*x,4*(x+y),2*(x+2*y+z),mid),depth+1),
                   bernstein((mid,2*(y+2*z+w),4*(z+w),8*w),depth+1))
    return bernstein(a)

def replay():
    with TemporaryDirectory() as tmp:
        t=Path(tmp)
        run([sys.executable,HERE/'prepare.py',t/'roster'],check=True)
        for compiler,name,src,args in [('cc','arc','arc-filter.c',['-std=c11']),('c++','weights','one_weight.cpp',['-std=c++20'])]:
            run([compiler,'-O3','-Wall','-Wextra','-Werror',*args,HERE/src,'-o',t/name],check=True)
        counts={}
        for target in [96,97]:
            with (t/'roster').open('rb') as inp:
                p=run([t/'arc','17',str(target)],stdin=inp,capture_output=True,check=True)
            assert p.stdout==((t/'roster').read_bytes() if target==96 else b'')
            counts[str(target)]=p.stderr.decode().strip()
        with (t/'roster').open('rb') as inp,(t/'rows').open('wb') as out:
            p=run([t/'weights','17',t/'cubics'],stdin=inp,stdout=out,stderr=-1,check=True)
        rows=(t/'rows').read_text().splitlines()
        assert len(rows)==2028 and all(tuple(map(int,r.split()[:2]))==(i,405) for i,r in enumerate(rows))
        polynomials=[tuple(map(int,r.split())) for r in (t/'cubics').read_text().splitlines()]
        assert len(set(polynomials))==len(polynomials)>0
        runs=dict(arc_search=counts,weighted=p.stderr.decode().strip(),cubic_count=len(polynomials),
                  maximum_Bernstein_depth=max(map(polynomial,polynomials)),
                  cubic_sha256=sha256((t/'cubics').read_bytes()).hexdigest(),
                  weighted_rows_sha256=sha256((t/'rows').read_bytes()).hexdigest())
        print(json.dumps(runs,indent=2))
        stored=HERE/'receipt.json'
        if stored.exists():assert json.loads(stored.read_text())==runs
        return runs

if __name__=='__main__':replay()
