"""Search for inequivalent positive taxicab rectangles with the same cross ratio."""
from argparse import ArgumentParser
from array import array
from bisect import bisect_right
from fractions import Fraction as F
from math import gcd
from pathlib import Path
from subprocess import PIPE, Popen
from tempfile import TemporaryDirectory
import sys
from sympy import integer_nthroot

base = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(base / 'structure'))
from pair_join import libraries, unit, P

def integral_root(n):
    q, exact = integer_nthroot(n,3)
    assert exact
    return int(q)

def upper(d,x):
    return F(integral_root(x.numerator**3+d*x.denominator**3), x.denominator)

def rectangle(first,second):
    x,y=first
    z,w=second
    assert 0<x<z and 0<y<w and y**3-x**3==w**3-z**3
    return (1,*sorted([y/x,z/x]),w/x)

def scan(groups,edges):
    lib=libraries(groups,[])
    rows=[]
    for d, roots in sorted(lib.items()):
        if len(roots)>1:
            rows.append([(x,upper(d,x)) for x in sorted(roots)])
    if edges:
        with Path(edges).open() as data:
            next(data)
            for line in data:
                a,b,c,d,e,f=map(int,line.split())
                u,v,w=F(a,b),F(c,d),F(e,f)
                assert 1<u and 1<v and 1+w**3==u**3+v**3
                rows.append([(F(1),u),(v,w)])
    starts=array('I',[0])
    for pairs in rows:
        starts.append(starts[-1]+len(pairs))
    def get(ix):
        g=bisect_right(starts,ix)-1
        return rows[g][ix-starts[g]]
    hits=finite=trivial=0
    seen=set()
    with TemporaryDirectory() as tmp:
        signs=Path(tmp)/'points'
        with signs.open('w') as out:
            for row in rows:
                print(len(row),file=out)
                for x,y in row:
                    ratio=unit(x/y)
                    print(ratio,pow(ratio,-1,P),file=out)
        with Popen([base/'structure'/'join_pairs',signs],stdout=PIPE,text=True) as proc:
            for line in proc.stdout:
                a,b=map(int,line.split())
                R,S,T,U=[get(ix) for ix in [a>>32,a&0xffffffff,b>>32,b&0xffffffff]]
                x,y=R;z,w=S
                xx,yy=T;zz,ww=U
                q=x*w/(z*y)
                if q!=xx*ww/(zz*yy):
                    continue
                assert 0<q<1
                hits+=1
                r1,r2=rectangle(R,S),rectangle(T,U)
                if r1==r2:
                    trivial+=1
                    continue
                tie=(q,*sorted((r1,r2)))
                if tie in seen:
                    continue
                seen.add(tie)
                print('DISTINCT',q,r1,r2,flush=True)
            if proc.wait():
                raise RuntimeError('incomplete join')
    print('groups',len(rows),'positive point records',starts[-1],'pair_records',sum(len(r)*(len(r)-1)//2 for r in rows),'equal_q',hits,'same_rectangle',trivial,'inequivalent_ties',len(seen),flush=True)
if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--groups',nargs='*',default=[])
    ap.add_argument('--edges')
    a=ap.parse_args()
    scan(a.groups,a.edges)

