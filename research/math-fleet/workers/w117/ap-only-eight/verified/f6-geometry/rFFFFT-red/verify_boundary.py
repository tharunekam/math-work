"""Verify the 18-cell exact RUP census using unit propagation on its monotone boundary."""
from hashlib import sha256
from pathlib import Path
import json
import sys

def cnf(path,digest):
    data=path.read_bytes()
    assert sha256(data).hexdigest()==digest
    return [list(map(int,line.split()[:-1])) for line in data.splitlines()[1:]]

def closure(rows, positive):
    known=set(positive)
    while True:
        changed=False
        for clause in rows:
            if any(x in known for x in clause):
                continue
            missing=[x for x in clause if -x not in known]
            if not missing:
                return None
            if len(missing)==1:
                known.add(missing[0])
                changed=True
        if not changed:
            return sorted(known,key=abs)

def main():
    original,geo,receipt=map(Path,sys.argv[1:])
    rows=cnf(original,"0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729")
    signed=cnf(geo,"771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e")
    r=json.loads(receipt.read_bytes())
    values=r["positives"]
    assert len(values)==18 and len(set(values))==18 and r["source_row_id"]==21632
    assert signed[29]==r["source_geometry_row"]
    base=[*rows,signed[29]]
    minima=r["minima"]
    masks=[sum(1<<values.index(v) for v in guard) for guard in minima]
    assert len(masks)==6 and all(closure(base,s) is None and closure(rows,s) is not None for s in minima)
    def contains_minimum(mask):
        return any(mask & m == m for m in masks)
    total=1<<len(values)
    positive=bytearray(contains_minimum(mask) for mask in range(total))
    maxima=[]
    for mask in range(total):
        if positive[mask]:
            continue
        if all(positive[mask | (1<<k)] for k in range(len(values)) if not mask & (1<<k)):
            guard=[v for i,v in enumerate(values) if mask & (1<<i)]
            facts=closure(base,guard)
            assert facts is not None
            maxima.append({"removed":[v for v in values if v not in guard],"fixed_literals":len(facts)})
    assert len(maxima)==24 and sum(positive)==32 and r["subsets"]==total and r["conflicts"]==32
    print(json.dumps({"minimal_conflict_seeds":len(masks),"maximal_nonconflicts":len(maxima),
                      "conflicting_subsets":sum(positive),"nonconflicting_subsets":total-sum(positive),
                      "boundary":maxima},separators=(",",":")))

if __name__=="__main__":
    main()
