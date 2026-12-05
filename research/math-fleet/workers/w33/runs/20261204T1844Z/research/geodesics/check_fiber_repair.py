#!/usr/bin/env python3
"""Exact replay of the multi-fiber repair criterion on Q3.
For each of the three possible free-coordinate cardinalities m=0,1,2,
exhaust every square-free graph H, and every legal collection K of new
internal fiber graphs. Compute each crossing-block minimum vertex cover
by brute force, then verify the repaired graph and minimal deletion cost.
No extrapolation or Lean acceptance is asserted.
"""
import itertools, json

def edges(n):
    return [(v,v^(1<<i)) for i in range(n) for v in range(1<<n) if not v>>i&1]

def squares(n, es):
    ind = {e:i for i,e in enumerate(es)}
    masks=[]
    for i,j in itertools.combinations(range(n),2):
        for v in range(1<<n):
            if v & ((1<<i)|(1<<j)): continue
            u,w,z=v^(1<<i),v^(1<<j),v^(1<<i)^(1<<j)
            masks.append(sum(1<<ind[e] for e in [(v,u),(v,w),(u,z),(w,z)]))
    return masks

def subsets(mask):
    s=mask
    while True:
        yield s
        if not s:return
        s=(s-1)&mask

def isfree(mask,faces):
    return all(mask & f != f for f in faces)

def run(m):
    n=3; k=n-m; N=1<<n; M=1<<m
    es=edges(n); ind={e:i for i,e in enumerate(es)}; faces=squares(n,es)
    internal=edges(m); out=edges(k)
    old=[h for h in range(1<<len(es)) if isfree(h,faces)]
    best=max(h.bit_count() for h in old)
    imask=sum(1<<i for i,(v,w) in enumerate(es) if (v^w)<M)
    ks=[h for h in subsets(imask) if isfree(h,faces)]
    # Each crossing block consists of corresponding edges between two adjacent fibers.
    # A conflict is an internal base edge retained by BOTH endpoint fibers.
    blocks=[]
    for y,z in out:
        cross=[1<<ind[(y*M+x,z*M+x)] for x in range(M)]
        pairs=[(1<<a | 1<<b, (1<<ind[(y*M+a,y*M+b)]) | (1<<ind[(z*M+a,z*M+b)])) for a,b in internal]
        blocks.append((cross,pairs))
    # Precompute all pairwise conflicts and minimum deletion masks per block.
    cache={}; cases=0; global_cases=0; strictly_better=0; worst_margin=None; equality=0; witness=None
    for H in old:
        # All costs depend only on K's internal edges and H's crossing edges.
        for K in ks:
            key=(H&~imask,K)
            if key not in cache:
                delete=0; cost=0; half=0
                for cross,pairs in blocks:
                    T=sum(1<<x for x,e in enumerate(cross) if H&e)
                    conflicts=[p for p,req in pairs if p&T==p and K&req==req]
                    # Exact cover by all subsets; tie break by smallest numeric mask.
                    C=min((c for c in subsets(T) if all(c&p for p in conflicts)),key=lambda c:(c.bit_count(),c))
                    cost+=C.bit_count(); half+=T.bit_count()//2
                    delete|=sum(e for x,e in enumerate(cross) if C>>x&1)
                repaired=K | (H&~imask&~delete)
                assert isfree(repaired,faces)
                assert (H&~imask).bit_count()-(repaired&~imask).bit_count()==cost
                # Independent brute-force over ALL retained crossing edges confirms
                # that splitting into crossing blocks gives the true minimum.
                actual=min((d.bit_count() for d in subsets(H&~imask) if isfree(K | (H&~imask&~d),faces)),default=999)
                assert actual==cost
                assert cost<=half
                cache[key]=(cost,half)
            cost,half=cache[key]; cases+=1
            if cost<half: strictly_better+=1
            if H.bit_count()==best:
                global_cases+=1
                margin=(H&imask).bit_count()+cost-K.bit_count()
                assert margin>=0
                if margin==0:equality+=1
                worst_margin=margin if worst_margin is None else min(worst_margin,margin)
                if K.bit_count()>(H&imask).bit_count() and cost<half and witness is None:
                    witness={'H_mask':H,'K_internal_mask':K,'gain':K.bit_count()-(H&imask).bit_count(),'repair_cost':cost,'sum_floor_half_boundary':half}
    return dict(n=n,m=m,edge_order=es,graphs=len(old),maximum_edges=best,internal_competitors=len(ks),cases=cases,distinct_crossing_cases=len(cache),global_cases=global_cases,strictly_better_than_sum_floor_half_boundary=strictly_better,minimum_global_slack=worst_margin,global_equality_cases=equality,strict_comparison_witness=witness)

if __name__=='__main__':
    print(json.dumps({'status':'passed','checks':[run(m) for m in [0,1,2]]},indent=2))
