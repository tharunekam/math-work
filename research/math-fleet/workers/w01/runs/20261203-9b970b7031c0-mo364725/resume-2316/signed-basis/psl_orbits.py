"""Exact PSL(2,q) orbit incidences of 5-subsets; distinguish square determinant."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
import json
import sys


def build(q):
    inv=[0]+[pow(i,-1,q) for i in range(1,q)]
    sq={i*i%q for i in range(1,q)}
    ns=next(i for i in range(2,q) if i not in sq)
    def b(a,c):
        if a==q: return 1
        if c==q: return -1
        return a-c
    @lru_cache(None)
    def orbit(s):
        s=tuple(s)
        rec=[]
        for a,e,c in permutations(s,3):
            v=tuple(sorted((b(z,e)*b(c,a)*inv[(b(z,a)*b(c,e))%q])%q for z in s if z not in (a,e,c)))
            sign=int((b(c,a)*b(c,e)*b(e,a))%q in sq)
            rec.append((v,sign))
        key=min(v for v,sign in rec)
        signs=[sign for v,sign in rec if v==key]
        # label 2 denotes a single unsplit orbit
        lab=2 if len(set(signs))==2 else signs[0]
        stabilizer=len(signs)//(2 if lab==2 else 1)
        return (key,lab),stabilizer
    def reps(k):
        out={}
        for rest in combinations(range(2,q),k-3):
            s=(0,1,q)+rest
            key,st=orbit(s)
            out[key]=(s,st)
            if key[1]!=2 and (key[0],1-key[1]) not in out:
                t=tuple(ns*z%q if z!=q else q for z in s)
                kk,ss=orbit(t)
                assert kk==(key[0],1-key[1]) and ss==st
                out[kk]=(t,ss)
        return sorted(out.items())
    g=q*(q*q-1)//2
    rows=reps(4); cols=reps(5)
    ix={k:i for i,(k,_) in enumerate(rows)}
    rs=[g//st for k,(s,st) in rows]
    cs=[]
    for k,(s,st) in cols:
        f=g//st
        freq=Counter(ix[orbit(tuple(t))[0]] for t in combinations(s,4))
        deg={r:f*n//rs[r] for r,n in freq.items()}
        assert all(rs[r]*deg[r]==f*n for r,n in freq.items())
        cs.append({'key':k,'rep':s,'facets':f,'degrees':deg})
    assert sum(rs)==comb(q+1,4) and sum(c['facets'] for c in cs)==comb(q+1,5)
    return {'q':q,'rows':rs,'columns':cs}


if __name__=="__main__":
    print(json.dumps(build(int(sys.argv[1]))))
