"""Refine previously open W02 cubes with exhaustive Boolean splits and check leaf proofs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from residual_rup import OriginalFormula, read_inputs, replay
from solve_shard import read_lrat


def save_json(path,obj,compress=False):
    raw = (json.dumps(obj,separators=(",",":"))+"\n").encode()
    data = gzip.compress(raw,compresslevel=6,mtime=0) if compress else raw
    stage=path.with_suffix(".partial")
    stage.write_bytes(data)
    os.replace(stage,path)


def run(args):
    root=Path(__file__).resolve().parent
    policy=json.loads((root/"frontier"/"search-plan.json").read_bytes())
    raw=(root/"frontier"/"signed-separation.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()==policy["signed_separation_sha256"]
    record=json.loads(raw)["frontier"][args.index]
    assert record["index"]==args.index
    parent=record["cube"]
    db,_,_=read_inputs(root/"inputs")
    oracle=OriginalFormula(db)
    body=(root/"inputs"/"formula.cnf").read_bytes().split(b"\n",1)[1]
    args.out.mkdir(exist_ok=True,parents=True)
    leaves=[]
    def split(cube,address,depth):
        reason,_,choices=oracle.propagate(cube,[])
        if reason is not None or depth==0 or not choices:
            leaves.append((address,cube))
            return {"leaf":address}
        candidates=[i for i in range(1,279) if choices & (1<<i)]
        v=candidates[len(candidates)//2]
        assert v not in cube and -v not in cube
        return {"variable":v,"when_true":split([v]+cube,address+"T",depth-1),
                "when_false":split([-v]+cube,address+"F",depth-1)}
    tree=split(parent,"r",policy["depth"])
    save_json(args.out/"tree.json",{"source":policy["signed_separation_sha256"],"parent":args.index,
                                    "cube":parent,"tree":tree,"guards":dict(leaves)})
    checked,open_leaves=[],[]
    with tempfile.TemporaryDirectory() as temp:
        formula,proof=Path(temp)/"restricted.cnf",Path(temp)/"restricted.lrat"
        for address,cube in leaves:
            steps,_=oracle.proof(cube,0,1)
            if steps is None:
                formula.write_bytes(f"p cnf 278 {len(db)+len(cube)}\n".encode()+body+
                                    "".join(f"{v} 0\n" for v in cube).encode())
                q=subprocess.run([args.solver,"--plain","--lrat","--no-binary","-q","-c",
                                  str(policy["conflicts"]),str(formula),str(proof)],capture_output=True,text=True)
                if q.returncode==20:
                    steps=read_lrat(db,cube,proof)
                elif q.returncode!=0:
                    (args.out/f"solver-{address}.txt").write_text(q.stdout+"\n"+q.stderr)
                    raise ValueError((address,q.returncode))
            if steps is None:
                open_leaves.append(address)
                continue
            replay(db,cube,steps)
            save_json(args.out/f"case-{address}.json.gz",{"frontier_index":args.index,
                      "path":address,"cube":cube,"original_clauses":len(db),"steps":steps},True)
            checked.append(address)
            print(f"frontier {args.index}/{address}: {len(steps)} checked original RUP steps",flush=True)
    assert len(set(checked)|set(open_leaves))==len(leaves) and not set(checked)&set(open_leaves)
    save_json(args.out/"result.json",{"parent":args.index,"leaves":len(leaves),
              "checked":checked,"remaining":open_leaves,"all_children_replayed":not open_leaves,
              "whole_h4":False,"run":os.environ.get("GITHUB_RUN_ID")})
    print(f"frontier {args.index}: {len(checked)} checked, {len(open_leaves)} unresolved",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--index",type=int,required=True)
    parser.add_argument("--solver",required=True)
    parser.add_argument("--out",type=Path,required=True)
    run(parser.parse_args())
