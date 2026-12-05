"""Discover original-CNF coverage trees of specified guards with no additional premises."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import time


def hash_bytes(b):
    return hashlib.sha256(b).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input",type=Path)
    parser.add_argument("projections",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("words",nargs="+")
    parser.add_argument("--binary",type=Path,required=True)
    parser.add_argument("--budget",type=int,default=500000)
    a = parser.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    cnf = a.input/"inputs/formula.cnf"
    source = hash_bytes(cnf.read_bytes())
    assert source=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    hist = (a.input/"frontier/signed-separation.json").read_bytes()
    assert hash_bytes(hist)=="71c1d494f7539da69a048e858f690864600738fdcdd4c227983259176f9f5ac0"
    parent = json.loads(hist)["frontier"][6]["cube"]
    projections = json.loads(a.projections.read_bytes())
    assert projections["parent"]==parent
    for w in a.words:
        split=next(r["split"] for r in projections["projections"] if r["path"]==w)
        guard=split+parent
        temporary=a.output/(w+".ptree.new")
        cmd=[str(a.binary.resolve()),str(cnf),str(temporary),str(a.budget),*map(str,guard)]
        start=time.monotonic()
        proc=subprocess.run(cmd,text=True,capture_output=True)
        if proc.returncode not in (0,3):
            raise RuntimeError(f"search exited {proc.returncode} for {w}: {proc.stderr}")
        result=json.loads(proc.stdout)
        result.update(path=w,cube=guard,formula_sha256=source,budget=a.budget,
                      frontier_sha256=hash_bytes(hist),seconds=round(time.monotonic()-start,4))
        if result["complete"]:
            raw=temporary.read_bytes()
            assert len(raw)==result["operations"]*2
            packed=gzip.compress(raw,compresslevel=6,mtime=0)
            (a.output/(w+".ptree.gz")).write_bytes(packed)
            result.update(tree_bytes=len(packed),raw_tree_sha256=hash_bytes(raw),
                          tree_sha256=hash_bytes(packed))
        temporary.unlink()
        (a.output/(w+"-discovery.json")).write_text(json.dumps(result,indent=2)+"\n")
        print(w,result["complete"],result["visits"],result["seconds"],flush=True)


if __name__=="__main__":
    main()
