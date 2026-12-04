"""Compare six singleton mixed determinants against independent Cayley-Menger expansions."""

from ast import literal_eval
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import sys

WORK=Path(__file__).resolve().parent.parent/"matching_rigidity"
sys.path.insert(0,str(WORK))
from thirteen_multi_algebra import angular_coordinates,rows,graph
from thirteen_cross_gram import determinant,options


def chord(i,j):
    return (i,(j-i)%13) if (j-i)%13<=6 else (j,(i-j)%13)


def plus(a,b,sign=1):
    result=a.copy()
    for k,c in b.items(): result[k]=result.get(k,0)+sign*c
    return {k:c for k,c in result.items() if c}


def multiply(a,b):
    result=defaultdict(Fraction)
    for k,c in a.items():
        for h,d in b.items(): result[tuple(x+y for x,y in zip(k,h))]+=c*d
    return {k:c for k,c in result.items() if c}


def expand(poly):
    result={}
    for k,c in poly:
        if any(k):
            result[k]=Fraction(c,2)
            result[tuple(-j for j in k)]=Fraction(c,2)
        else: result[k]=c
    return result


def cm(polys,arity):
    unit={(0,)*arity:1}
    edges={ij:expand(poly) for ij,poly in zip(combinations(range(4),2),polys)}
    total={}
    for perm in permutations(range(5)):
        if any(perm[i]==i for i in range(5)): continue
        term=unit
        for i,j in enumerate(perm):
            if i and j: term=multiply(term,edges[tuple(sorted((i-1,j-1)))])
        inversions=sum(i>j for i,j in combinations(perm,2))
        total=plus(total,term,(-1)**inversions)
    return total


def main():
    targets={}
    for row in (WORK/'thirteen_five_eight.txt').read_text().splitlines():
        if not row.startswith("mixed "):continue
        prefix,quartets=row.split(" quartets ")
        labels,dim=prefix.split(" variables ")
        # Hull labels are tuples and the angular word is a trailing no-space field.
        prefix,word=labels[6:].rsplit(" ",1)
        split=prefix.index(") (")+1
        J,K=literal_eval(prefix[:split]),literal_eval(prefix[split:])
        Q,=literal_eval(quartets)
        targets[(J,K,word)]=Q
    assert len(targets)==6
    verified=[]
    paths=three_angle=0
    for J,K,b,r,size in rows('thirteen_five_eight_ranks.txt'):
        edges,ns,good,arcs,_,_,_=graph(J,K)
        eight=None
        for i in range(13):
            if len(ns[i])!=1:continue
            chain=[i]
            while len(chain)==1 or len(ns[chain[-1]])==2:
                following=[j for j in ns[chain[-1]] if j not in chain]
                if not following:break
                chain.append(following[0])
            if len(chain)==8 and len(ns[chain[-1]])==1:
                eight=chain
                break
        equal_path=False
        if eight:
            signs=set()
            steps=set()
            for u,v,w in zip(eight,eight[1:],eight[2:]):
                turns=sum(i>j for i,j in combinations((u,v,w),2))%2
                signs.add(turns)
                first=u if (w-u)%13==1 else w
                assert set((first,(first+1)%13))=={u,w}
                steps.add(b[first])
            equal_path=len(signs)==1 and len(steps)==1
        paths+=equal_path
        if not equal_path and len(set(b)-{0})==3:
            three_angle+=1
            assert all(r[(i,1)]==(b[i],b[i]) for i in good)
            assert any(len(U)==2 and [b[j] for j in U]==[1,1] and r[t]==(3,3) for t,U in arcs)
        key=J,K,''.join(map(str,b))
        if key not in targets:continue
        Q=targets[key]
        raw=angular_coordinates(J,K,b)
        n=len(set(b)-{0})
        assert n in (1,2), (key,n)
        fixed=defaultdict(list)
        for t,g in raw.items():
            fixed[tuple(sorted(g.items()))].append(t)
        witnesses={}
        for poly,chords in fixed.items():
            feasible=set(range(1,9))
            for t in chords:
                feasible.intersection_update(range(r[t][0],r[t][1]+1))
            if len(feasible)==1:
                witnesses[poly]=next(iter(feasible))
        row,=[op for op in options(r,raw) if op[2]==Q]
        count,_,_,opts=row
        assert count==1
        polys=[]
        cross=[]
        for (i,j),choice in zip(combinations(Q,2),opts):
            poly,=choice
            t=chord(i,j)
            if t in raw:
                assert poly==tuple(sorted(raw[t].items()))
            else:
                lo,hi=r[t]
                assert lo==hi==witnesses[poly]
                cross.append(((i,j),lo))
            polys.append(poly)
        standalone=cm(polys,n)
        assert standalone==expand(determinant(tuple(polys)))
        assert standalone
        verified.append(Q)
        print(key[2],Q,"forced cross ranks",cross,"Laurent terms",len(standalone))
    assert (len(verified),paths,three_angle)==(6,44,4)
    print("independent uniform signed paths, remaining ternary sums",paths,three_angle)
    print("six nonzero exact Cayley-Menger identities matched")


if __name__=="__main__":
    main()
