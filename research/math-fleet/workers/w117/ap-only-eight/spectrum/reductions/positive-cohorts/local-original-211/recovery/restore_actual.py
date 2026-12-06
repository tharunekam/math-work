"""Recreate completed original ordinal tapes and publish their verified Git chunks."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def digest(data):
    return hashlib.sha256(data).hexdigest()


def recover(base, roster, cid, expected, work, export, publish):
    sys.path.insert(0,str(base))
    from hosted_original import formula
    from split_archives import cut
    g=json.loads(roster.read_bytes())
    identity=digest(json.dumps(g,separators=(",",":")).encode())
    if identity!="ab64f5eb458fba4c4c2f26fbc3ce2b76ff7e8d538268bc85a84e61ed4bd1af73":
        raise ValueError("incorrect canonical signed roster")
    if not (base/"roster.json").exists():
        (base/"roster.json").write_bytes(roster.read_bytes())
    src=formula()
    if digest(src)!="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729":
        raise ValueError("incorrect original DIMACS")
    if not (base/"original.cnf").exists():(base/"original.cnf").write_bytes(src)
    for original,binary in [("ranked_original.c","ranked-c"),("verify_source.c","verify-source")]:
        if not (base/binary).is_file():
            subprocess.run(["cc","-std=c11","-O3","-Wall","-Wextra",base/original,"-o",base/binary],check=True)
    from collect import collect
    s=json.loads(expected.read_bytes())
    if not s["complete"] or s["guard"]!=g[cid] or s["id"]!=cid:
        raise ValueError("unverified or mismatched historical case")
    case=work/"cases"/str(cid);case.mkdir(parents=True,exist_ok=True)
    for child in s["children"]:
        pick=child["pick"];seed=child["seed"];out=case/str(pick);out.mkdir(exist_ok=True)
        order=out/"order.u16";rawfile=out/"source.u16"
        subprocess.run(["node",base/"edge_order.cjs",json.dumps(seed),order],check=True)
        if digest(order.read_bytes())!=child["ordering_sha256"]:raise ValueError("different signed order")
        env={**os.environ,"W117_EDGE_ORDER":str(order)}
        expected_nodes=child["replay"]["nodes"]
        result=subprocess.run([base/"ranked-c",base/"original.cnf",rawfile,str(expected_nodes+1),*map(str,seed)],capture_output=True,env=env)
        if result.returncode!=20:raise ValueError(("previous proof did not reproduce",cid,pick,result.stdout,result.stderr))
        raw=rawfile.read_bytes()
        verified=json.loads(subprocess.run([base/"verify-source",base/"original.cnf",rawfile,*map(str,seed)],check=True,capture_output=True).stdout)
        if digest(raw)!=child["raw_sha256"] or any(verified[k]!=v for k,v in child["replay"].items()):
            raise ValueError(("different original proof",cid,pick))
        zipped=gzip.compress(raw,compresslevel=2,mtime=0)
        if digest(zipped)!=child["gzip_sha256"]:
            for os_tag in [3,255]:
                candidate=zipped[:9]+bytes([os_tag])+zipped[10:]
                if digest(candidate)==child["gzip_sha256"]:
                    zipped=candidate;break
        if digest(zipped)!=child["gzip_sha256"]: raise ValueError("gzip transport mismatch")
        (out/"original.u16.gz").write_bytes(zipped)
        rawfile.unlink()
    (case/"summary.json").write_text(json.dumps(s,separators=(",",":")))
    out=work/"archives";out.mkdir(exist_ok=True)
    collect(case,out)
    bits=out/"parts"/str(cid)
    m=cut(out/(str(cid)+".zip"),bits)
    export.mkdir(parents=True,exist_ok=True)
    if publish:
        cp=base.parent.parent/"lean/exact87"
        sys.path.insert(0,str(cp))
        from github_checkpoint import publish as attach
        scope="research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/local-original-211/archives"
        files={p.name:p.read_bytes() for p in bits.iterdir()}
        commit=attach(scope,str(cid),files,f"W117 preserve independently reconstructed original proof bytes for case {cid}")
        m["published_commit"]=commit
    else:
        shutil.copyfile(out/(str(cid)+".zip"),export/(str(cid)+".zip"))
    (export/(str(cid)+".json")).write_text(json.dumps(m,indent=2)+"\n")
    print("VERIFIED_PRIOR_ORIGINAL",cid,m["original_words"],m["sha256"],m.get("published_commit"),flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser()
    for name in ("base","roster","expected","work","export"):a.add_argument(name,type=Path)
    a.add_argument("id",type=int);a.add_argument("--publish",action="store_true")
    v=a.parse_args()
    recover(v.base.resolve(),v.roster.resolve(),v.id,v.expected.resolve(),v.work.resolve(),v.export.resolve(),v.publish)
