"""Decode the original lex masks and check the self-contained colex rows and witnesses."""
import argparse
from collections import Counter
import gzip
import hashlib
from itertools import combinations
import json
import math
from pathlib import Path
import subprocess

ap=argparse.ArgumentParser()
ap.add_argument("roster_gz",type=Path)
ap.add_argument("rows",type=Path)
args=ap.parse_args()
raw=args.roster_gz.read_bytes()
def gitblob(b):
    return hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()
assert gitblob(raw)=="1be94bd44a2c213b441ecca0fce9752245056c2d"
original=json.loads(gzip.decompress(raw))
assert {k:len(v) for k,v in original.items()}=={"s11e101":2732,"s11e102":40,"s11e103":0}
alphabet=tuple(range(11))
lex=list(combinations(alphabet,3))
colex=sorted(lex,key=lambda e:tuple(reversed(e)))
quadwords=list(combinations(alphabet,4))
quartets=[tuple(combinations(q,3)) for q in quadwords]
def aut_order(edges):
    degree=[sum(i in e for e in edges) for i in alphabet]
    weights=[[sum(i!=j and i in e and j in e for e in edges) for j in alphabet] for i in alphabet]
    labels=[(degree[i],tuple(sorted((degree[j],weights[i][j]) for j in alphabet))) for i in alphabet]
    candidates=[[j for j in alphabet if labels[i]==labels[j]] for i in alphabet]
    order=sorted(alphabet,key=lambda i:(len(candidates[i]),-degree[i],i))
    perm=[]
    def go(n,used):
        if n==11:return 1
        i=order[n]; total=0
        for j in candidates[i]:
            if used>>j&1:continue
            if any(weights[i][u]!=weights[j][v] for u,v in perm):continue
            if any((tuple(sorted((i,u1,u2))) in edges)!=(tuple(sorted((j,v1,v2))) in edges)
                   for (u1,v1),(u2,v2) in combinations(perm,2)):continue
            perm.append((i,j));total+=go(n+1,used|(1<<j));perm.pop()
        return total
    return go(0,0)
data=args.rows.read_bytes()
if data[:2]==b"\x1f\x8b":data=gzip.decompress(data)
records=[x.split() for x in data.decode().splitlines() if x and not x.startswith("#")]
assert len(records)==2772
hist=Counter();stabs=Counter();labels=Counter();winners=[];nodes=0
for index,rec in enumerate(records):
    idx,edges,origin,mask,aut,arcs,ordered=map(int,rec[:7])
    assert idx==index and origin==(idx if edges==101 else idx-2732)
    E={t for j,t in enumerate(colex) if mask>>j&1}
    assert len(E)==edges and mask>>165==0
    word=original["s11e"+str(edges)][origin]
    assert E=={t for j,t in enumerate(lex) if word[j]=="1"}
    assert all(s not in E or t not in E or u not in E or v not in E for s,t,u,v in quartets)
    outs=tuple(map(int,rec[7].split(",")))
    assert len(outs)==11 and sum(m.bit_count() for m in outs)==arcs and 6*edges+3*arcs==ordered
    for i,neighbours in enumerate(outs):
        assert 0<=neighbours<2048 and not (neighbours>>i&1)
        selected=[j for j in alphabet if neighbours>>j&1]
        assert all(not (outs[j]>>i&1) for j in selected)
        assert all(tuple(sorted((i,j,k))) not in E for j,k in combinations(selected,2))
    need_aut=aut_order(E)
    assert aut==need_aut and math.factorial(11)%aut==0
    labels[edges]+=math.factorial(11)//aut
    hist[edges,arcs,ordered]+=1;stabs[aut]+=1;nodes+=int(rec[8])
    if ordered==732:winners.append(dict(roster_index=index,ordinary_colex=str(mask),automorphisms=aut,outgoing=outs))
max_remaining=max((2*e+a,e,a) for e in range(101) for a in range(56)
                  if e+11*math.comb(a//11,2)+(a%11)*(a//11)<=165)
assert max_remaining==(243,100,43)
assert max(k[2] for k in hist)==732 and len(winners)==40
print(json.dumps({"roster_git_blob":gitblob(raw),"families":len(records),
       "histogram":[{"ordinary":e,"maximum_arcs":a,"ordered_score":s,"classes":hist[e,a,s]} for e,a,s in sorted(hist)],
       "labelled_ordinary_by_size":dict(sorted(labels.items())),
       "automorphism_orders":dict(sorted(stabs.items())),"native_search_nodes":nodes,
       "all_smaller_boundary":{"largest_twice_edges_plus_arcs":243,"witness_count_parameters":[100,43]},
       "extremal_ordinary_orbits":len(winners),"example":winners[0]},indent=2))
