"""Given a 3x2, try each library point on one vertical gap and test the third cube directly."""
import argparse
from fractions import Fraction as F
from functools import cache
from collections import Counter
from pathlib import Path
from sympy import factorint, integer_nthroot
from pair_join import libraries
from homothetic import grid

@cache
def normalize(gap):
    f=factorint(gap)
    scale=1
    for p,e in f.items():scale*=int(p)**(e//3)
    return gap//scale**3,scale
def scan(cores,groups):
    stats=Counter()
    for ix,line in enumerate(Path(cores).open()):
        r=list(map(int,line.split()));stats['cores']+=1
        for i,j in [(0,1),(0,2),(1,2)]:
            k=3-i-j
            a,b=r[2*i],r[2*j]
            D,h=normalize(b**3-a**3)
            if D not in groups:continue
            stats['gap_libraries']+=1
            third=r[2*k]**3-a**3
            for x in groups[D]:
                lo=h*x
                if lo in (a,r[2*i+1]):continue
                stats['tested']+=1
                n,q=lo.as_integer_ratio()
                N=n**3+third*q**3
                if N<=0:stats['nonpositive_third']+=1;continue
                g,ok=integer_nthroot(N,3)
                if not ok:continue
                hi,valid=integer_nthroot(n**3+(b**3-a**3)*q**3,3);assert valid
                rr={i:lo,j:F(int(hi),q),k:F(int(g),q)}
                mat=[r[s*2:s*2+2]+[rr[s]] for s in range(3)]
                if len({u for row in mat for u in row})<9:stats['repeated']+=1;continue
                assert all(mat[u][v]**3+mat[0][0]**3==mat[0][v]**3+mat[u][0]**3 for u in range(3) for v in range(3))
                print('WITNESS',ix,mat,flush=True);stats['witness']+=1
    print(dict(stats))
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('cores');ap.add_argument('groups',nargs='+')
    args=ap.parse_args();scan(args.cores,libraries(args.groups,[]))
