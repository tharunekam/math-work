"""Check supplied color witnesses by explicit D5 actions; does not run a coloring search."""
import hashlib
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2]
SOURCE = BASE/"math_resume_erdos1013/remaining_core/next_step/witness_22.json"
PACK = HERE.parent/"W22_SINGLE_CERTIFICATES.json"
hash_file = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()


def check():
    source = json.loads(SOURCE.read_text())
    pack = json.loads(PACK.read_text())
    pair_receipt = json.loads((HERE/"W22_PAIR_ELIGIBILITY.json").read_text())
    assert hash_file(SOURCE) == pack["source_sha256"] == pair_receipt["source_sha256"]
    n = source["vertices"]
    neighbors = {i:set() for i in range(n)}
    for u,v in source["edges"]:
        neighbors[u].add(v)
        neighbors[v].add(u)
    records = pack["cycles"]
    unique = set()
    supplied = source["five_coloring"]
    assert all(supplied[u]!=supplied[v] for u,v in source["edges"])
    status = Counter()
    verified = extends = edge_total = 0
    order_hist = Counter()
    for rec in records:
        ds=set(rec["cycle"])
        ident=tuple(sorted(ds))
        assert len(ds)==5 and ident not in unique
        unique.add(ident)
        assert all(len(neighbors[v]&ds)==2 for v in ds)
        start=min(ds)
        cycle=[start,min(neighbors[start]&ds)]
        while len(cycle)<5:
            (v,)=(neighbors[cycle[-1]]&ds)-{cycle[-2]}
            assert v not in cycle
            cycle.append(v)
        assert cycle[-1] in neighbors[start]
        autos=[{v:cycle[(off+sign*i)%5] for i,v in enumerate(cycle)} for off in range(5) for sign in (-1,1)]
        states=[]
        marked=[]
        for v in range(n):
            old=neighbors[v]&ds
            if v in ds:
                marked.append(len(states))
                states.append((v,None))
                continue
            orbit={frozenset(p[x] for x in old) for p in autos}
            images=sorted(orbit,key=lambda image:sum(1<<i for i in image))
            marked.append(len(states)+images.index(old))
            states.extend((v,image) for image in images)
        order_hist[len(states)] += 1
        a,b=rec["marked_status"],rec["free_status"]
        status[f"{a},{b}"]+=1
        colors=rec.get("colors")
        if not colors:
            assert a!=1 and b!=1
            continue
        colors=tuple(int(c) for c in colors)
        assert (a==1 or b==1) and len(colors)==len(states) and all(0<=c<=4 for c in colors)
        oldlabels = tuple(colors[i] for i in marked)
        same = (oldlabels==tuple(supplied))
        if a==1: assert same
        extends += int(same)
        verified += 1
        inverse_identity={i:v for v,i in enumerate(marked)}
        assert len(inverse_identity)==n
        checked=0
        for i,j in combinations(range(len(states)),2):
            u,I=states[i];v,J=states[j]
            if I is None and J is None:
                edge=v in neighbors[u]
            elif I is None:
                edge=u in J
            elif J is None:
                edge=v in I
            else:
                edge=v in neighbors[u] and I.isdisjoint(J)
            if i in inverse_identity and j in inverse_identity:
                assert edge == (inverse_identity[j] in neighbors[inverse_identity[i]])
            if edge:
                assert colors[i]!=colors[j]
                checked+=1
        edge_total+=checked
        assert all(oldlabels[u]!=oldlabels[v] for u,v in source["edges"])
    assert len(unique)==len(records)==pair_receipt["induced_five_cycles"]
    return {"source_sha256":hash_file(SOURCE),"certificates_sha256":hash_file(PACK),
            "distinct_induced_cycles":len(unique),"verified_target_5colorings":verified,
            "exact_supplied_marked_extensions":extends,
            "verified_marked_pairs":verified*(n*(n-1)//2),"other_marked_colorings":verified-extends,"total_verified_target_edges":edge_total,
            "provided_status_counts":dict(status),"compressed_order_histogram":dict(order_hist),
            "no_coloring_search_performed":True}


if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
