"""Independently verify every comparison and every rare-distance rank in the positive Gram embeddings."""
import argparse
import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from sympy import Poly, QQ, Rational, Symbol

x=Symbol("x")


def read(path):
    return json.loads(path.read_text())


def poly(raw):
    return Poly.from_list([Rational(v) for v in reversed(raw if isinstance(raw,list) else [raw])],x,domain=QQ)


@lru_cache(None)
def interval_roots(f,a,b):
    return f.count_roots(a,b) if f.degree()>0 else 0


def verify(source,folder):
    nine=read(source/"fifteen/solutions9.json")["by_pattern"]
    ten=read(source/"data/solutions.json")
    words={9:read(source/"certificates/L9.json")["patterns"],10:read(source/"data/L10.json")["patterns"]}
    raw=read(folder/"gram-frames.json")
    signs=read(folder/"frame-signs.json")["frame_intervals"]
    report=read(folder/"ordered-embeddings.json")
    expected={}
    for n,p,o,frame,factor in raw["orbit_frames"]:
        for index,interval in enumerate(signs[frame]["intervals"]):
            if interval["sign"]*int(factor)>0:
                expected[n,p,o,index]=(poly(raw["frames"][frame]["F"]),Rational(interval["low"]),Rational(interval["high"]))
    seen=set()
    comparisons=0
    hist=defaultdict(Counter)
    for row in report["embeddings"]:
        key=tuple(row[k] for k in ("sites","pattern","orbit","root"))
        assert key not in seen and key in expected
        seen.add(key)
        n,p,o,_=key
        f,lower,upper=expected[key]
        a,b=map(Rational,row["interval"])
        assert lower<=a<b<=upper and f.eval(a) and f.eval(b) and interval_roots(f,a,b)==1
        value=nine[p]["solutions"][o] if n==9 else ten[p][o]
        lengths=list(map(poly,value["lengths"]))
        order=row["descending"]
        assert sorted(order)==list(range(len(lengths)))
        ordered=[lengths[j] for j in order]+[poly(0)]
        for bigger,smaller in combinations(ordered,2):
            d=bigger-smaller
            assert d.eval(a)>0 and d.eval(b)>0 and interval_roots(d,a,b)==0
            comparisons+=1
        counts=Counter(words[n][p])
        freq=[counts[j] for j in order]
        assert sum(freq)==n*(n-1)//2 and freq==row["multiplicities"]
        ranks=[i for i,k in enumerate(freq,1) if 0<k<=n]
        assert ranks==row["rare_ranks"] and ranks[0]==1
        hist[f"{n} sites, {len(order)} lengths"][str(ranks[1])]+=1
    assert seen==set(expected) and len(seen)==report["positive_embeddings"]==800
    assert comparisons==report["comparisons"]==16416 and dict(hist)==report["second_rare_rank_histograms"]
    for witness in report["witnesses"].values():
        assert witness in report["embeddings"]
    print(json.dumps(dict(embeddings=len(seen),comparisons=comparisons,second_rare_ranks=hist),sort_keys=True))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("certificates",type=Path)
    args=p.parse_args()
    verify(args.source,args.certificates)
