"""Evaluate the upstream four-point parity predicate on all 8,008 six-subsets."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re

def classify(bits):
    points=range(16)
    paint=dict(zip(combinations(points,3),((bits>>i)&1 for i in range(560))))
    even={q for q in combinations(points,4) if sum(paint[t] for t in combinations(q,3))%2==0}
    good=[s for s in combinations(points,6) if all(q in even for q in combinations(s,4))]
    counts=Counter(s[-1]-s[0] for s in good)
    endpoints=Counter((s[0],s[-1]) for s in good)
    return {"total_six_subsets":8008,"even_six_sets":len(good),"span_counts":dict(sorted(counts.items())),
            "endpoints":[{"lo":a,"hi":b,"count":count} for (a,b),count in sorted(endpoints.items())],
            "minimum_span":min(counts),"sample_of_minimum_span":next(s for s in good if s[-1]-s[0]==min(counts))}
if __name__=="__main__":
    source=Path(__file__).with_name("EndpointWitness.lean").read_text()
    records={name:classify(int(re.search(r"def "+name+r" : Nat := (\d+)",source)[1])) for name in ("colorBits","fourBits")}
    print(json.dumps(records,indent=2))
