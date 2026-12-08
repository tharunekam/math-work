"""Summarize completed triangle circle-seed numerical field and position ledgers."""
from pathlib import Path
import hashlib,json,sys

root=Path(sys.argv[1])
first,end=map(int,sys.argv[2:4])
out=[]
for i in range(first,end):
    files=[root/f"{i}.json",root/f"fields-{i}.json",root/f"cliques-{i}.json"]
    raw=[p.read_bytes() for p in files]
    phase,fields,cliques=map(json.loads,raw)
    assert all(d["chart"]==i for d in (phase,fields,cliques))
    assert [s["phasePolynomial"] for s in phase["supports"]]==[s["phasePolynomial"] for s in fields["results"]]
    assert [len(s["ids"]) for s in phase["supports"]]==[s["recordCount"] for s in fields["results"]]
    atoms=sum(len(q["atoms"]) for f in fields["results"] for q in f["eligible"])
    assert all(len(q["wild"])<10 for f in fields["results"] for q in f["eligible"])
    assert atoms==len(cliques["graded"])+len(cliques["pending"])
    hist={}
    for q in cliques["graded"]:
        for size,rare,multiplicity in q["large_subsets_by_order_and_rare_count"]:
            hist[size,rare]=hist.get((size,rare),0)+multiplicity
    out.append(dict(chart=i,words=phase["words"],wild=len(phase["wild"]),real_factors=phase["realFactors"],
                    fields=len(phase["supports"]),atoms=atoms,pending=cliques["pending"],
                    max_order=max([0]+[q["maximum"] for q in cliques["graded"]]),
                    large_counts=[[s,r,v] for (s,r),v in sorted(hist.items())],
                    violations=sum(len(t["violations"]) for t in cliques["graded"]),
                    sha256=[hashlib.sha256(x).hexdigest() for x in raw]))
print(json.dumps(out,separators=(",",":")))
