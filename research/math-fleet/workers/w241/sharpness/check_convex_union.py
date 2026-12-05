"""Exhaustively check common-endpoint monochromatic unions on three through six vertices."""
import itertools
import json
import sys

def audit(n):
    triples=list(itertools.combinations(range(n),3))
    bits={t:1<<i for i,t in enumerate(triples)}
    packets=[]
    for q in itertools.combinations(range(n),4):
        selectors=[bits[t] for t in itertools.combinations(q,3)]
        allowed={sum(b*k for b,k in zip(pattern,selectors)) for pattern in itertools.product((0,1),repeat=4)
                 if sum(a!=b for a,b in zip(pattern,pattern[1:]))<=1}
        packets.append((sum(selectors),allowed))
    sub={}
    for lo,hi in itertools.combinations(range(n),2):
        choices=[]
        for mask in range(1<<(hi-lo-1)):
            points=(lo,*(p for p in range(lo+1,hi) if mask>>(p-lo-1)&1),hi)
            if len(points)<3:continue
            choices.append((frozenset(points),sum(bits[t] for t in itertools.combinations(points,3))))
        sub[lo,hi]=choices
    colorings=joins=mixed=full=0
    for color in range(1<<len(triples)):
        if any(color&mask not in allowed for mask,allowed in packets):continue
        colorings+=1
        for (lo,hi),ss in sub.items():
            neg=[p for p,ts in ss if color&ts==0]
            pos=[p for p,ts in ss if color&ts==ts]
            for a in neg:
                for b in pos:
                    joins+=1
                    if a&b!={lo,hi}:raise ValueError("unexpected common interior")
                    for x,y,z in itertools.combinations(sorted(a|b),3):
                        if bool(color&bits[x,y,z])!=bool(color&bits[lo,y,hi]):
                            raise ValueError("unexpected triple orientation")
                        mixed+=1
                    if len(a|b)==6:full+=1
    return {"points":n,"all_colorings":1<<len(triples),"packet_colorings":colorings,"opposite_chain_pairs":joins,
            "triples_checked_in_unions":mixed,"six_vertex_unions":full,"intersection_failures":0,"orientation_failures":0}
if __name__=="__main__":
    print(json.dumps([audit(n) for n in range(3,7)],indent=2))
