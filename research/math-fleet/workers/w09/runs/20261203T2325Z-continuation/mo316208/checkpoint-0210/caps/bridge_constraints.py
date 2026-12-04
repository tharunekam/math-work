"""Domain-consistent congruences for signed residues at one pole."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
from bridge_residues import moduli
from bridge_local_cp import poles
def filter_arcs(es,locked):
    original=set(es);candidates=set(es);steps=0
    def collide(a,b):
        return a[0]==b[0] or a[1]==b[1] or a==b[::-1]
    while True:
        steps+=1;by=defaultdict(list)
        for e in candidates:
            for z,w in poles(e):by[z].append((e,w))
        remove=set()
        for z in set(by)|{z for z,v in locked.items()if v}:
            terms=by[z];q=locked[z]
            if not terms:
                if q:return [],steps,False
                continue
            den=lcm(q.denominator,*(v.denominator for e,v in terms));target=-int(q*den)
            groups=defaultdict(list)
            for e,w in terms:
                a,b=e
                key=('long',-min(e)) if min(e)<0 else ('high',min(e),max(e))
                groups[key].append((e,int(den*w)))
            groups=list(groups.values());opts=[]
            for g in groups:
                choices=[(0,())]+[(w,(e,)) for e,w in g]
                choices.extend((w+v,(e,f))for (e,w),(f,v) in combinations(g,2) if not collide(e,f))
                opts.append(choices)
            mods=moduli(dict(enumerate([abs(target),*(abs(w) for g in groups for e,w in g)])),den)
            for md in mods:
                # Empty group or one whose every option is zero mod md needs no DP.
                ix=[i for i,g in enumerate(opts) if any(w%md for w,es in g)]
                mask=(1<<md)-1
                def rot(x,n):
                    k=n%md;return ((x<<k)|(x>>(md-k)))&mask
                front=[1]
                for i in ix:
                    b=0
                    for w in {w%md for w,es in opts[i]}:b|=rot(front[-1],w)
                    front.append(b)
                if not front[-1]>>(target%md)&1:return [],steps,False
                back=1<<(target%md)
                for j in range(len(ix)-1,-1,-1):
                    i=ix[j];new=[(w,es)for w,es in opts[i] if rot(front[j],w)&back]
                    opts[i]=new;b=0
                    for w in {w%md for w,es in new}:b|=rot(back,-w)
                    back=b
            for g,options in zip(groups,opts):
                supported={e for w,es in options for e in es}
                remove.update(e for e,w in g if e not in supported)
        if not remove:return sorted(candidates),steps,True
        candidates-=remove
