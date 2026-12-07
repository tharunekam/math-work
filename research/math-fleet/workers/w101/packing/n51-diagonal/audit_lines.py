"""Report the first branching prefix whose residual skyline fails exact line cover."""
import hashlib
import json
from pathlib import Path
import sys

from audit_frontiers import apply, skyline_moves
from line_covers import line_obstruction


def check(cases):
    rows=[]
    for case in cases:
        first=case["first_corner"]
        path=list(map(int,case["next"]["raw"].split("resume=")[1].strip().split(",")))
        state=([[0]*126,[0]*176],[0,0],set(range(1,52)))
        for depth,rank in enumerate(path+[None]):
            moves=skyline_moves(*state,first)
            if moves:
                obstruction=line_obstruction(state[0],state[2])
                if obstruction:
                    rows.append(dict(first_corner=first,prefix=path[:depth],remaining=sorted(state[2]),
                                     original_children=len(moves),**obstruction))
                    break
            if rank is None:
                break
            score,move=moves[rank]
            assert sum(s==score for s,_ in moves)==1
            state=apply(*state,move)
    return dict(paths=len(cases),with_excluded_branching_prefix=len(rows),certificates=rows)


if __name__ == "__main__":
    base=Path(__file__).resolve().parent
    archives=[
        (base.parent/"n51-skyline-receipts/47486919164/coverage.json","110a3d4ccbab8af448e10261ae18794a6e752fd83df43f1bbaf856dd096a29c9"),
        (base/"first-continuation.json","594061b954a2ba7f479d050b3540817aca37e3cb4f7cdcef330c3d833c14f91b")]
    out={}
    for file,digest in archives:
        payload=file.read_bytes()
        assert hashlib.sha256(payload).hexdigest()==digest
        out[digest]=check(json.loads(payload)["cases"])
    json.dump(out,sys.stdout,indent=2)
    print()
