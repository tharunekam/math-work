"""Recover every six-clique deletion and its private points in the rank-seven archive."""
import hashlib
import itertools
import json
from collections import Counter
from functools import reduce
from operator import or_
from pathlib import Path


base = Path(__file__).resolve().parent
source = base / "models-7.json"
answers = []
hist = Counter()
for family in json.loads(source.read_bytes()):
    support = reduce(or_,family)
    if support.bit_count() != 12:
        continue
    assert len(family)==len(set(family))==7
    assert sum(b.bit_count()*(b.bit_count()-1)//2-1 for b in family)<=23
    assert all((a&b).bit_count()<=1 for a,b in itertools.combinations(family,2))
    candidates = []
    for row in family:
        core = [m for m in family if m!=row]
        if not all(a&b for a,b in itertools.combinations(core,2)):
            continue
        private = row & ~reduce(or_,core)
        assert private != 0 and (support & ~private).bit_count() <= 11
        candidates.append(dict(row=row,private=private,core=core,privateCount=private.bit_count()))
    if candidates:
        hist[tuple(sorted(c["privateCount"] for c in candidates))]+=1
        answers.append(dict(family=family,peels=candidates))
result = dict(inputSha256=hashlib.sha256(source.read_bytes()).hexdigest(),
    supportTwelveWithSixClique=len(answers),histogram=[dict(privateCounts=k,families=v) for k,v in sorted(hist.items())],
    models=answers)
(base/"rank-seven-peels.json").write_text(json.dumps(result,indent=2)+"\n")
print(result["supportTwelveWithSixClique"],result["histogram"])
