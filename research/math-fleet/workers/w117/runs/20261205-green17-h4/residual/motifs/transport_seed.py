"""Transport a verified seed exclusion by isometries of its used progression clauses."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from residual_rup import read_inputs, replay


def transport(root, path):
    database,ledger,_=read_inputs(root/"inputs")
    row=json.loads(gzip.decompress(path.read_bytes()))
    n=row["original_family_clause_count"]
    assert n==len(database)-142
    families=database[:n]
    index={frozenset(c):i for i,c in enumerate(families,1)}
    assert len(index)==n
    trace=row["geometric_steps"]
    seed=row["seed"]
    replay(families,seed,trace)
    used=sorted({h for _,hs in trace for h in hs if h<=n})
    support={abs(v) for i in used for v in families[i-1]}
    support.update(seed)
    support.update(abs(v) for c,_ in trace for v in c)
    lo,hi=min(support),max(support)
    candidates=[]
    sets=list(map(lambda r:set(r["cube"]),ledger))
    for sign,start,end in [(1,1-lo,278-hi),(-1,hi+1,lo+278)]:
        for offset in range(start,end+1):
            def move(v):
                shifted=sign*abs(v)+offset
                assert 1<=shifted<=278
                return shifted if v>0 else -shifted
            xseed=list(map(move,seed))
            renumber={i:index[frozenset(map(move,families[i-1]))] for i in used}
            mapped=[[list(map(move,c)),[renumber[h] if h<=n else h for h in hs]] for c,hs in trace]
            replay(families,xseed,mapped)
            full=[[c,[h if h<=n else h+142 for h in hs]] for c,hs in mapped]
            replay(database,xseed,full)
            ids=[k for k,g in enumerate(sets) if set(xseed)<=g]
            candidates.append({"sign":sign,"offset":offset,"seed":xseed,"ledger_ids":ids,
                               "replayed_steps":len(mapped)})
    return {"source":path.name,"source_gzip_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
            "used_family_clauses":len(used),"support_interval":[lo,hi],
            "all_placements":candidates}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("root",type=Path)
    p.add_argument("source",type=Path)
    a=p.parse_args()
    print(json.dumps(transport(a.root,a.source),separators=(",",":")))
