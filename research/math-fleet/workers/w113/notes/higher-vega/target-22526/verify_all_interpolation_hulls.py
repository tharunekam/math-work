"""Reconstruct every equality face of the 55 physical interpolation hulls."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json
from verify_strict_joins import adjacent, decode, controls, read, HOST_EDGES, authenticate_maps

def members(mask):
    while mask:
        low=mask & -mask
        yield low.bit_length()-1
        mask ^= low

def maximal_cliques(adj):
    def visit(chosen,possible,excluded):
        if not possible:
            if not excluded:
                yield chosen
            return
        pivot=max(members(possible|excluded),key=lambda i:(possible&adj[i]).bit_count())
        for i in members(possible&~adj[pivot]):
            yield from visit(chosen+(i,),possible&adj[i],excluded&adj[i])
            possible ^= 1<<i
            excluded |= 1<<i
    return visit((),(1<<len(adj))-1,0)

@lru_cache(None)
def host_map(vertices):
    source={i:[j for j in vertices if adjacent(i,j)] for i in vertices}
    host=[sum(1<<j for j in range(13) if tuple(sorted((i,j))) in HOST_EDGES) for i in range(13)]
    def extend(mapping,allowed):
        if len(mapping)==len(vertices):
            assert all(tuple(sorted((mapping[i],mapping[j]))) in HOST_EDGES for i in vertices for j in source[i])
            return mapping
        i=min((i for i in vertices if i not in mapping),key=lambda i:allowed[i].bit_count())
        for v in members(allowed[i]):
            newer=dict(allowed)
            for j in source[i]:
                newer[j]&=host[v]
            if all(newer[j] for j in source[i] if j not in mapping):
                done=extend({**mapping,i:v},newer)
                if done is not None:
                    return done
        return None
    return extend({},{i:(1<<13)-1 for i in vertices})

def verify(p, terminal):
    W=p["extremeRays"]
    sharps=set(p["sharp"])
    sites=p["sites"]
    nb=[sum(1<<k for k,y in enumerate(sites) if adjacent(x,y)) for x in sites]
    N=[list(members(m)) for m in nb]
    masses=list(map(sum,W))
    I=668
    Jmasks=[j for j in range(1,1<<len(sites)) if not (j&I) and all(not (j&nb[i]) for i in members(j))]
    def mass(i,mask):
        return sum(W[i][k] for k in members(mask))
    assert all(not (nb[i]&I) for i in members(I))
    stats={"flag":p["flag"],"hulls":0,"zeroCliques":0,"deduplicatedCones":0,
           "sharpSubhulls":0,"hostHomomorphisms":0,"independentFillSplits":0,"explicitTerminals":0,
           "largestExactClique":0,"zeroControlPairs":0,"fullDimensional":0}
    used=set()
    @lru_cache(None)
    def certify(rows):
        stats["deduplicatedCones"]+=1
        if all(i in sharps for i in rows):
            stats["sharpSubhulls"]+=1
            return
        occupied=tuple(j for k,j in enumerate(sites) if any(W[i][k] for i in rows))
        if host_map(occupied) is not None:
            stats["hostHomomorphisms"]+=1
            return
        if rows in terminal:
            used.add(rows)
            Q=controls([W[i] for i in rows],terminal[rows],N)
            assert all(Q[k][k]>0 for k,i in enumerate(rows) if i not in sharps)
            stats["explicitTerminals"]+=1
            return
        assert all(5*mass(i,I)==2*masses[i] for i in rows),("missing positive packet",rows)
        candidates=[]
        for J in Jmasks:
            if any(10*mass(i,J)<masses[i] for i in rows):
                continue
            if any(5*mass(i,nb[j]&I)>masses[i] for i in rows for j in members(J) if any(W[h][j] for h in rows)):
                continue
            for j in members(J):
                # Price must hold on ALL rays of the current cone, including a ray
                # where this particular site has zero weight.
                if any(5*mass(i,nb[j]&I)>masses[i] for i in rows):
                    continue
                zero=tuple(i for i in rows if W[i][j]==0)
                tied=tuple(i for i in rows if 5*mass(i,nb[j]&I)==masses[i])
                if len(zero)<len(rows) and len(tied)<len(rows):
                    candidates.append((max(len(zero),len(tied)),len(zero)+len(tied),J,j,zero,tied))
        assert candidates,("missing split",rows)
        _,_,J,j,zero,tied=min(candidates)
        assert all(5*mass(i,nb[k]&I)<=masses[i] for i in rows for k in members(J)
                   if any(W[h][k] for h in rows))
        stats["independentFillSplits"]+=1
        if zero:
            certify(zero)
        if tied:
            certify(tied)
    for g in p["hullGroups"]:
        for extra in g["hulls"]:
            stats["hulls"]+=1
            entries=list(zip(p["sharp"],g["anchor"],strict=True))+extra
            Y=[decode(W[i],code) for i,code in entries]
            D=[[sum(y[k] for k in ks) for ks in N] for y in Y]
            def gap(i,j):
                cost=sum(x*y for x,y in zip(Y[i],D[j],strict=True))
                return 4*masses[entries[i][0]]*masses[entries[j][0]]-25*cost
            assert all(gap(i,j)>=0 for i in range(len(entries)) for j in range(i+1))
            ties=[i for i in range(len(entries)) if gap(i,i)==0]
            adj=[sum(1<<k for k,j in enumerate(ties) if i!=j and gap(i,j)==0) for i in ties]
            stats["zeroControlPairs"]+=sum(m.bit_count() for m in adj)//2
            for cell in maximal_cliques(adj):
                rows=tuple(sorted({entries[ties[k]][0] for k in cell}))
                assert all(gap(ties[a],ties[b])==0 for a,b in combinations(cell,2))
                stats["zeroCliques"]+=1
                stats["largestExactClique"]=max(stats["largestExactClique"],len(rows))
                certify(rows)
    assert used==set(terminal)
    rankrow=next(a["hulls"] for a in read("sharp-hull-join-receipt.json") if a["single"]["flag"]==p["flag"])
    stats["fullDimensional"]=rankrow["fullDimensional"]
    return stats

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--classification",type=Path,default=Path(__file__).resolve().parent.parents[2]/"release/all-weightings/Vega13-equality.md")
    args=ap.parse_args()
    authenticate_maps(args.classification)
    small=read("last-equality-cliques.json")
    print(json.dumps([verify(read("sharp-joins-"+str(u)+".json"),{tuple(r["rays"]):r["terms"] for r in small if r["flag"]==u}) for u in (2,34)],indent=2))
