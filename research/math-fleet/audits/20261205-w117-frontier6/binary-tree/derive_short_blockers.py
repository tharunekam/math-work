"""Find small signed exclusions from an exact disjoint coverage snapshot, then replay them."""
import argparse
from array import array
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def sha(b):return hashlib.sha256(b).hexdigest()


def derive(name, tree, fixed, known, parents, source):
    if name in known:
        raw=gzip.decompress((source/(name+".ptree.gz")).read_bytes())
        expected=json.loads((source/(name+"-joined.json")).read_bytes())
        assert sha(raw)==expected["raw_tree_sha256"]
        pairs=array("H");pairs.frombytes(raw)
        if sys.byteorder!="little":pairs.byteswap()
        # Compute every subtree length once so a fixed split discards the other branch
        # without even reading its internal operations.
        sizes=array("I")
        for i,v in enumerate(pairs):
            if not v:sizes.append(1);continue
            r=sizes[i-1];l=sizes[i-1-r];sizes.append(1+l+r)
        assert sizes[-1]==len(pairs)
        restricted=array("H")
        def go(i):
            v=pairs[i]
            if not v:
                restricted.append(0);return
            blue=i-1;red=blue-sizes[blue]
            if v in fixed:go(red)
            elif -v in fixed:go(blue)
            else:
                go(red);go(blue);restricted.append(v)
        go(len(pairs)-1)
        if sys.byteorder!="little":restricted.byteswap()
        return restricted.tobytes(),{"source":name,"source_tree_sha256":sha(raw)}
    if "variable" not in tree:raise ValueError("candidate visits an unresolved leaf")
    x=tree["variable"]
    if x in fixed:return derive(name+"T",tree["when_true"],fixed,known,parents,source)
    if -x in fixed:return derive(name+"F",tree["when_false"],fixed,known,parents,source)
    l,lr=derive(name+"T",tree["when_true"],fixed|{x},known,parents,source)
    r,rr=derive(name+"F",tree["when_false"],fixed|{-x},known,parents,source)
    return l+r+struct.pack("<H",x),{"split":x,"red":lr,"blue":rr}


def main():
    p=argparse.ArgumentParser()
    p.add_argument("inputs",type=Path);p.add_argument("projections",type=Path)
    p.add_argument("snapshot",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--binary",type=Path,required=True)
    a=p.parse_args()
    graph=json.loads(a.projections.read_bytes());cover=json.loads((a.snapshot/"coverage.json").read_bytes())
    raw=(a.inputs/"frontier/signed-separation.json").read_bytes();assert sha(raw)==cover["source_frontier_sha256"]
    parent=json.loads(raw)["frontier"][6]["cube"];assert graph["parent"]==parent
    cnf=a.inputs/"inputs/formula.cnf";assert sha(cnf.read_bytes())==cover["source_cnf_sha256"]
    known=set(cover["maximal_disjoint"])
    leaves=[r for r in graph["projections"] if len(r["path"])==6]
    live=[r["split"] for r in leaves if not any(r["path"].startswith(k) for k in known)]
    cells=sorted({abs(x) for r in leaves for x in r["split"]})
    forbidden=[]
    for k in (1,2,3):
        for vs in itertools.combinations(cells,k):
            for signs in itertools.product([1,-1],repeat=k):
                q=frozenset(v*s for v,s in zip(vs,signs))
                if any(t<=q for t in forbidden):continue
                if all(any(-x in split for x in q) for split in live):forbidden.append(q)
    a.output.mkdir(parents=True,exist_ok=True);results=[]
    for index,query in enumerate(forbidden):
        ordered=sorted(query,key=abs);tag="query-"+str(index)
        data,scheme=derive("r",graph["tree"],set(query),known,parent,a.snapshot)
        packed=gzip.compress(data,compresslevel=6,mtime=0)
        with tempfile.NamedTemporaryFile() as t:
            t.write(data);t.flush()
            cmd=[str(a.binary.resolve()),str(cnf),t.name,*map(str,ordered+parent)]
            proc=subprocess.run(cmd,capture_output=True,text=True)
        if proc.returncode:raise ValueError((ordered,proc.returncode,proc.stderr))
        receipt=json.loads(proc.stdout);assert receipt["verified"] and receipt["operations"]==len(data)//2
        receipt.update(query=ordered,conditional_clause=[-x for x in ordered],base_guard=parent,routing=scheme,
                       source_cnf_sha256=cover["source_cnf_sha256"],source_frontier_sha256=sha(raw),
                       source_coverage_sha256=sha((a.snapshot/"coverage.json").read_bytes()),raw_tree_sha256=sha(data),
                       tree_sha256=sha(packed),verifier_sha256=sha(a.binary.read_bytes()),tree_bytes=len(packed))
        (a.output/(tag+".ptree.gz")).write_bytes(packed)
        (a.output/(tag+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
        results.append(receipt)
        print(ordered,receipt["operations"],receipt["total_hints"],flush=True)
    (a.output/"minimal-exclusions.json").write_text(json.dumps(results,indent=2)+"\n")


if __name__=="__main__":main()
