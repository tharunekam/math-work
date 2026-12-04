"""All eight-site subsets of a regular m-gon, 8<=m<=16, exact old-hit radii.
The full regular 8-gon follows the earlier complete-core theorem. The only
possible one-old sites for a 9-gon minus one vertex are on its vacant axis.
"""
from itertools import combinations,permutations
from collections import Counter,defaultdict
from functools import cache
import argparse,json
import sympy as sy


def run(m):
    K=sy.QQ.cyclotomic_field(2*m);z=K.unit;one=K.one;pows=[one]
    for _ in range(1,2*m):pows.append(pows[-1]*z)
    root=lambda n:pows[n%(2*m)];co=lambda n:root(n)+root(-n)
    d=[2*one-co(2*j) for j in range(m//2+1)];full=(1<<m)-1
    def move(bits,k,sg):return sum(1<<((sg*j+k)%m) for j in range(m) if bits>>j&1)
    representatives={};covered=set();ct=Counter()
    for I in combinations(range(m),8):
        bits=sum(1<<i for i in I)
        if bits in covered:continue
        orb={move(bits,k,t) for k in range(m) for t in (-1,1)};covered.update(orb)
        J=tuple(sorted({min(j-i,m+i-j) for i,j in combinations(I,2)}));ct['dihedral_masks']+=1
        if len(J)>7:ct['already_eight_chords']+=1;continue
        representatives[I]=J
    @cache
    def sites(J):
        D=[d[i] for i in J];old=set(D);poss={}
        for s in range(1+(m%2==0)):
            P=list(dict.fromkeys(co(2*j-s) for j in range(m)));rs=set()
            for a,b in combinations(P,2):
                V=a-b;V2=V*V
                for di,dj in permutations(D,2):
                    U=dj-di
                    if U*U-a*U*V+(one-di)*V2!=K.zero:continue
                    r=U/V
                    if r not in (one,-one,K.zero):rs.add(r)
            for r in rs:
                for axis in range(s,2*m,2):
                    q,bc=r*root(axis),r*root(-axis)
                    if q in poss:continue
                    lengths=[r*r+one-r*co(2*j-axis) for j in range(m)];new=[v for v in dict.fromkeys(lengths) if v not in old]
                    colors=[(0 if a in old else 1<<new.index(a)) for a in lengths]
                    lines=[(1<<i)|(1<<j) for i,j in combinations(range(m),2) if (q-root(2*i))*(root(-2*j)-root(-2*i))==(bc-root(-2*i))*(root(2*j)-root(2*i))]
                    poss[q]=(colors,lines)
        return poss
    res=[];dist=Counter();special=[]
    for I,J in representatives.items():
        bits=sum(1<<i for i in I)
        if len(J)==4:
            # Small doubling puts these eight points in a regular8 or regular9.
            diffs={(i-j)%m for i in I for j in I};assert len(diffs) in (8,9)
            assert all((i-j)%m in diffs for i in diffs for j in diffs)
            if len(diffs)==8:ct['full_regular_eight']+=1;continue
            assert m==9
        possible=[]
        for q,(colors,lines) in sites(J).items():
            fresh=0
            for i in I:fresh|=colors[i]
            if fresh.bit_count()+len(J)>7 or any(bits&ln==ln for ln in lines):continue
            possible.append(q)
        if len(J)==4:
            assert not possible
            ct['regular_nine_minus_one']+=1;special.append({'mask':I,'two_old_noncentral_remaining':0,'one_old_axis_count':1});continue
        dist[len(possible)]+=1
        # The center is an overestimate when an antipodal pair is selected.
        if len(possible)+1>=8:res.append({'mask':I,'chord_steps':J,'noncentral_candidates':len(possible)})
    return {'m':m,'counts':dict(ct),'ordinary_noncentral_candidate_histogram':dict(sorted(dist.items())),'punctured_nine':special,'unresolved':res}


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('m',type=int);v=a.parse_args();print(json.dumps(run(v.m),indent=2))
