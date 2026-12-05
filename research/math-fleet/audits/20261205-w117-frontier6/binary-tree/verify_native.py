"""Independently verify original RUP coverage trees and merge disjoint opposite children."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import time


def digest(b):
    return hashlib.sha256(b).hexdigest()


def main():
    p=argparse.ArgumentParser()
    p.add_argument("inputs",type=Path)
    p.add_argument("projection",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("sources",type=Path,nargs="+")
    p.add_argument("--binary",type=Path,required=True)
    p.add_argument("--only",nargs="+")
    a=p.parse_args()
    orig=a.inputs/"inputs/formula.cnf"
    h=digest(orig.read_bytes())
    assert h=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    hist=(a.inputs/"frontier/signed-separation.json").read_bytes()
    assert digest(hist)=="71c1d494f7539da69a048e858f690864600738fdcdd4c227983259176f9f5ac0"
    parent=json.loads(hist)["frontier"][6]["cube"]
    ticket=json.loads(a.projection.read_bytes())
    assert ticket["parent"]==parent
    guards={"r":parent}
    for leaf in ticket["projections"]:
        word,extra=leaf["path"],list(reversed(leaf["split"]))
        assert len(extra)==len(word)-1
        for depth in range(1,len(word)):
            key=word[:depth+1]
            cube=list(reversed(extra[:depth]))+parent
            assert guards.setdefault(key,cube)==cube
    files={}
    for d in a.sources:
        for f in d.glob("*.ptree.gz"):
            w=f.name.removesuffix(".ptree.gz")
            if w in guards and (not a.only or w in a.only):files[w]=f
    a.output.mkdir(parents=True,exist_ok=True)
    binary=str(a.binary.resolve())
    provenance={"source_cnf_sha256":h,"source_frontier_sha256":digest(hist),
                "native_verifier_sha256":digest(Path(binary).read_bytes())}
    def verify(w,raw):
        with tempfile.NamedTemporaryFile() as tmp:
            tmp.write(raw);tmp.flush()
            t=time.monotonic()
            proc=subprocess.run([binary,str(orig),tmp.name,*map(str,guards[w])],capture_output=True,text=True)
            if proc.returncode:raise ValueError((w,proc.returncode,proc.stderr))
            item=json.loads(proc.stdout)
            assert item["verified"] and item["operations"]==len(raw)//2
            item.update(provenance,path=w,guard=guards[w],raw_tree_sha256=digest(raw),seconds=round(time.monotonic()-t,4))
            return item
    attested={}
    for w,f in sorted(files.items()):
        packed=f.read_bytes();raw=gzip.decompress(packed)
        receipt=a.output/(w+"-verified.json")
        item=json.loads(receipt.read_bytes()) if receipt.exists() else {}
        if (not item.get("verified") or item.get("tree_sha256")!=digest(packed)
                or item.get("native_verifier_sha256")!=provenance["native_verifier_sha256"]):
            item=verify(w,raw)
            item.update(tree_sha256=digest(packed),tree_bytes=len(packed))
            receipt.write_text(json.dumps(item,indent=2)+"\n")
        (a.output/(w+".ptree.gz")).write_bytes(packed)
        print(w,item["operations"],item["total_hints"],flush=True)
        attested[w]=item
    # Every merge is an exhaustive red/blue case split on one actual unassigned cell.
    active=set(attested)
    for n in (5,4,3,2,1):
        for k in sorted({w[:-1] for w in active if len(w)==n+1}):
            yes,no=k+"T",k+"F"
            if yes not in active or no not in active:continue
            v=guards[yes][0]
            assert guards[no][0]==-v and v>0 and guards[yes][1:]==guards[no][1:]==guards[k]
            assert not any(abs(l)==v for l in guards[k])
            outs=[]
            for w in (yes,no):
                outs.append(gzip.decompress((a.output/(w+".ptree.gz")).read_bytes()))
            raw=outs[0]+outs[1]+struct.pack("<H",v)
            packed=gzip.compress(raw,compresslevel=6,mtime=0)
            proof={"verified":True,"type":"opposite literal case split","path":k,"guard":guards[k],"split_dimacs":v,
                   "children":{x:attested[x]["tree_sha256"] for x in [yes,no]},
                   "tree_bytes":len(packed),"tree_sha256":digest(packed),"raw_tree_sha256":digest(raw),
                   "operations":sum(attested[x]["operations"] for x in [yes,no])+1,
                   "unit_conflicts":sum(attested[x]["unit_conflicts"] for x in [yes,no]),
                   "binary_resolutions":sum(attested[x]["binary_resolutions"] for x in [yes,no])+1,
                   "total_hints":sum(attested[x]["total_hints"] for x in [yes,no])+2,**provenance}
            (a.output/(k+".ptree.gz")).write_bytes(packed)
            (a.output/(k+"-joined.json")).write_text(json.dumps(proof,indent=2)+"\n")
            attested[k]=proof;active.difference_update((yes,no));active.add(k)
    overview={"historical_frontier_index":6,"explicit_depth_five_total":32,
              "complete_depth_five_children":sorted(files),"maximal_disjoint":sorted(active),
              "whole_historical_guard_checked":active=={"r"},"whole_H4_checked":False,**provenance}
    print(json.dumps(overview),flush=True)
    (a.output/"coverage.json").write_text(json.dumps(overview,indent=2)+"\n")


if __name__=="__main__":
    main()
