"""Join positive cubic-difference representations on exact homothetic lower-root triples."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from collections import Counter,defaultdict
import argparse
from homothetic import grid
P=(1<<61)-1
def unit(q):
    n,d=q.numerator,q.denominator
    while n%P==0:n//=P
    while d%P==0:d//=P
    return (n%P)*pow(d%P,-1,P)%P
def libraries(paths,raw):
    S=defaultdict(set)
    for src,israw in [(v,False) for v in paths]+[(v,True) for v in raw]:
        for row in Path(src).open():
            d,n,*a=map(int,row.split());assert len(a)>=3*n
            if not israw:
                generated,*a=a
                assert len(a)==3*n+2*generated
                S[d].update(F(a[i],a[i+1]) for i in range(3*n,len(a),2))
            for i in range(0,3*n,3):
                x,y,k=a[i:i+3]
                assert y**3-x**3==d*k**3
                S[d].add(F(x,k))
    return S
def scan(S):
    db={};cs=Counter();found=set()
    size=sum(map(len,S.values()))
    # Store pair indices in one integer. A dictionary entry expands to a list only for modular collisions.
    ds=sorted(d for d,L in S.items() if len(L)>=3)
    roots=[sorted(S[d]) for d in ds];bits=(max(map(len,roots))).bit_length();mask=(1<<bits)-1
    for k,L in enumerate(roots):
        units=[unit(q) for q in L]; inv=[pow(q,-1,P) for q in units]
        for i,j in combinations(range(len(L)),2):
            key=units[j]*inv[i]%P; rec=((k<<bits|i)<<bits|j)
            if key not in db:
                db[key]=rec
                continue
            vals=db[key];cs['modular_pair_matches']+=1
            for old in ([vals] if isinstance(vals,int) else vals):
                n=old>>(2*bits);ii=old>>bits&mask;jj=old&mask
                M=roots[n];lam=M[ii]/L[i]
                if L[j]*lam!=M[jj]:continue
                cs['exact_pair_matches']+=1
                common=[l for l in L if l*lam in S[ds[n]]]
                if len(common)<3:continue
                for T in combinations(common,3):
                    key2=ds[n],ds[k],lam,T
                    if key2 in found:continue
                    found.add(key2);U=tuple(l*lam for l in T)
                    Result=grid(F(ds[k]),T,F(ds[n]),U)
                    if Result=='repeated':cs['repeated']+=1
                    elif Result is not None:
                        print('WITNESS',ds[k],ds[n],T,U,Result,flush=True);cs['solutions']+=1
            if isinstance(vals,int):db[key]=[vals,rec]
            else:vals.append(rec)
        cs['pairs']+=len(L)*(len(L)-1)//2
        cs['triples_covered']+=len(L)*(len(L)-1)*(len(L)-2)//6
    print('All',len(S),'twists,',size,'distinct representations;',len(ds),'twists with triples;',dict(cs),flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--groups',nargs='*',default=[])
    ap.add_argument('--raw',nargs='*',default=[])
    args=ap.parse_args();scan(libraries(args.groups,args.raw))
