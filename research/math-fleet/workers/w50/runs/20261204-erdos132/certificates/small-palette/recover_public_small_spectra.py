"""Attach exact unordered edge multiplicities to every shape in Theorem 28.

Run with the seven-distances folder from alonamit1729/planar-distance-sets.
This repeats the original six/six_distances.py loop over all 282 embeddings.
No floating-point coordinates are used. The label order follows increasing
squared length at the chosen real embedding.
"""
import argparse
from collections import Counter
from functools import cmp_to_key
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys
import time

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("public",type=Path)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    public=args.public.resolve()
    inp={}
    for path in ("data/L10.json","data/solutions.json","fewdist.py","fifteen/fifteen.py","six/six_distances.py"):
        inp[path]=hashlib.sha256((public/path).read_bytes()).hexdigest()
    sys.path[:0]=[str(public),str(public/"fifteen")]
    import fewdist as fd
    from fifteen import shape_key
    patterns=fd.load_patterns(str(public/"data"/"L10.json"))
    soups=fd.load_solutions(str(public/"data"/"solutions.json"),patterns)
    result={}; seen_cores=0; time0=time.monotonic()
    for si,sols in enumerate(soups):
        for ti,sol in enumerate(sols):
            K=fd.place(sol.pattern,sol.lengths)
            cands,subsets=fd.grow(K,6-len(K.distances()))
            seen_cores+=len(sol.embeddings)
            for s in subsets:
                if not s:
                    continue
                X=K.with_points(cands[j] for j in s)
                n=len(X.points); k=len(X.distances())
                for root in sol.embeddings:
                    X.root=root
                    key=shape_key(X,root,sol.field)
                    if key in result:
                        continue
                    sign=(lambda a: sol.field.sign(a,root)) if sol.field else (lambda a:(a>0)-(a<0))
                    values=sorted(X.distances(),key=cmp_to_key(lambda a,b:sign(a-b)))
                    rank={v:j for j,v in enumerate(values)}
                    word=[rank[X.d2(p,q)] for p,q in combinations(X.points,2)]
                    assert len(word)==n*(n-1)//2 and set(word)==set(range(k))
                    canonical=fd.canonical(tuple(word),named=True)
                    assert canonical==key[1]
                    frequencies=[word.count(j) for j in range(k)]
                    row={"n":n,"k":k,"source_L10_index_zero_based":si,"length_solution_index_zero_based":ti,
                         "real_embedding":root,"extension_candidate_indices":list(s),
                         "labelled_upper_triangle":"".join(map(str,word)),
                         "named_canonical_key":str(canonical),
                         "ratios_key":str(key[0]),"ascending_frequency":frequencies,
                         "rare_count":sum(1<=v<=n for v in frequencies)}
                    result[key]=row
        if (si+1)%30==0:
            print(f"{si+1} ten-site patterns, {len(result)} shapes",flush=True)
    cells=Counter((x["n"],x["k"]) for x in result.values())
    assert cells=={(11,5):4,(11,6):64,(12,5):1,(12,6):14,(13,6):3} and seen_cores==282
    records=sorted(result.values(),key=lambda r:(r["n"],r["k"],r["ascending_frequency"],r["named_canonical_key"]))
    receipt={"source":"Alon Amit and Claude, The Largest Planar Seven-Distance Sets, Theorem 28",
             "inputs":inp,"input_embeddings":seen_cores,"wall_seconds":round(time.monotonic()-time0,3),
             "status":"EXACT_PUBLIC_WORD_REPLAY","lean_kernel_receipt":False,"rows":records}
    args.out.write_text(json.dumps(receipt,indent=2)+"\n")
    for cell in sorted(cells):
        print(cell,dict(sorted(Counter(x["rare_count"] for x in records if (x["n"],x["k"])==cell).items())))

if __name__=="__main__":
    main()
