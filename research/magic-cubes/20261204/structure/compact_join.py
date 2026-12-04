"""Exact cross-twist search. Every homothetic triple shares an ordered pair ratio."""
import argparse
from bisect import bisect_right
from collections import Counter
from itertools import accumulate, combinations
from math import comb
from pathlib import Path
from subprocess import Popen, PIPE
from tempfile import TemporaryDirectory
from fractions import Fraction
from pair_join import libraries, unit, P
from homothetic import grid

def scan(groups, executable, scale_output=None):
    ds=sorted(d for d,L in groups.items() if len(L)>=3)
    roots=[sorted(groups[d]) for d in ds]
    starts=[0,*accumulate(len(L) for L in roots)]
    def coord(i):
        g=bisect_right(starts,i)-1
        return g, i-starts[g]
    counts=Counter()
    seen=set()
    with TemporaryDirectory() as tmp:
        signatures=Path(tmp)/'signatures'
        with signatures.open('w') as out:
            for L in roots:
                print(len(L),file=out)
                for q in L:
                    s=unit(q)
                    print(s,pow(s,-1,P),file=out)
        with Popen([executable,signatures],stdout=PIPE,text=True) as proc:
            for line in proc.stdout:
                first,second=map(int,line.split())
                n,i=coord(first>>32); nn,j=coord(first&0xffffffff)
                m,k=coord(second>>32); mm,l=coord(second&0xffffffff)
                assert n==nn and m==mm and i<j and k<l
                X,Y=roots[n],roots[m]
                lam=Y[k]/X[i]
                if lam*X[j]!=Y[l]:continue
                counts['exact_pair_matches']+=1
                if len(X)>len(Y) or (len(X)==len(Y) and n>m):
                    X,Y=Y,X;n,m=m,n;lam=1/lam
                key=(n,m,lam)
                if key in seen:continue
                seen.add(key)
                if scale_output is not None:
                    # Two known matching lower roots accompany the proved scale.
                    M=roots[n];N=roots[m]
                    lo=[x for x in M if x*lam in groups[ds[m]]][:2]
                    print(ds[n],ds[m],lam,*lo,file=scale_output)
                common=[x for x in X if lam*x in groups[ds[m]]]
                if len(common)<3:continue
                counts['homothetic_intersections']+=1
                for lo in combinations(common,3):
                    hi=tuple(lam*x for x in lo)
                    out=grid(Fraction(ds[n]),lo,Fraction(ds[m]),hi)
                    counts['triples']+=1
                    if out is None:counts['identical_shifts']+=1
                    elif out=='repeated':counts['repeated_entries']+=1
                    else:print('WITNESS',ds[n],ds[m],lo,hi,out,flush=True);counts['witness']+=1
            if proc.wait()!=0:raise RuntimeError('sort/join incomplete')
    print('twists_total',len(groups),'representations_total',sum(map(len,groups.values())),
          'twists_with_triples',len(ds),'possible_triples',sum(comb(len(L),3) for L in roots),
          'unique_exact_scale_tests',len(seen),'outcomes',dict(counts),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--groups',nargs='*',default=[]);ap.add_argument('--raw',nargs='*',default=[])
    ap.add_argument('--scales',type=argparse.FileType('w'))
    args=ap.parse_args()
    scan(libraries(args.groups,args.raw),Path(__file__).with_name('join_pairs').resolve(),args.scales)
