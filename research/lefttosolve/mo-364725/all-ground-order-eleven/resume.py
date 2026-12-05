"""Resume signed census residues and retain every completed batch on the owning research branch."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

BRANCH = "research/math-fleet/w112"
BASE = Path("research/lefttosolve/mo-364725")


def publish(directory, packets, message):
    def git(*args, **kwargs):
        return subprocess.run(["git","-C",str(directory),*args],check=True,**kwargs)
    for attempt in range(15):
        git("fetch","--no-tags","--depth=1","origin","refs/heads/"+BRANCH)
        git("reset","--hard","FETCH_HEAD")
        writes = 0
        for relative, record in packets.items():
            path=directory / relative
            if path.exists():
                if json.loads(path.read_text()) != record:
                    raise ValueError(f"inconsistent previously published residue {relative}")
                continue
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(json.dumps(record,indent=2)+"\n")
            git("add","--",str(relative))
            writes+=1
        if not writes:
            return
        git("commit","-m",message)
        result=subprocess.run(["git","-C",str(directory),"push","origin","HEAD:refs/heads/"+BRANCH])
        if not result.returncode:
            return
        time.sleep(min(3+2*attempt,30))
    raise RuntimeError("worker branch advanced repeatedly during receipt publication")


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--source",type=Path,required=True)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--kind",choices=["tetra","universal"],required=True)
    p.add_argument("--group",type=int,default=0)
    opt=p.parse_args()
    source,archive=opt.source.resolve(),opt.archive.resolve()
    work=source/BASE
    for key,value in [("user.name","github-actions[bot]"),("user.email","41898282+github-actions[bot]@users.noreply.github.com")]:
        subprocess.run(["git","-C",str(archive),"config",key,value],check=True)
    if opt.kind=="tetra":
        # Original coarse shards 0 and 2 already have complete modulo-128 refinements.
        rel=BASE/"tetrahedron-order-eleven"/"native"
        for k in (12,13,14):
            path=rel/f"part-{k:02}.json"
            if (archive/path).exists():
                continue
            with tempfile.TemporaryDirectory() as tmp:
                subprocess.run(["python3",str(work/"tetrahedron-order-eleven"/"run.py"),"--workers","1","--output",tmp,str(k)],check=True)
                packet=json.loads((Path(tmp)/path.name).read_text())
            assert packet["part"]==k and packet["modulus"]==16
            assert packet["auditor_exit"]==packet["generator_exit"]==0
            publish(archive,{path:packet},f"MO-364725: verify and retain nine-point tetrahedron order-eleven shard {k}/16")
        return
    assert 0<=opt.group<8
    rel=BASE/"all-ground-order-eleven"/"native"/"mod1024"
    with tempfile.TemporaryDirectory() as tmp:
        auditor=Path(tmp)/"audit"
        subprocess.run(["g++","-std=c++20","-O3","-Wall","-Wextra","-Werror",str(work/"middle-order-eleven"/"replay_all.cpp"),"-o",str(auditor)],check=True)
        missing=[k for k in range(opt.group,1024,8) if not (archive/rel/f"part-{k:04}.json").exists()]
        for start in range(0,len(missing),8):
            batch=missing[start:start+8]
            result=subprocess.run(["python3",str(work/"all-ground-order-eleven"/"run.py"),"--audit-binary",str(auditor),
                                    *map(str,batch)],capture_output=True,text=True,check=True)
            records=list(map(json.loads,result.stdout.splitlines()))
            assert [r.get("part") for r in records]==batch
            packets={}
            for r in records:
                assert r["modulus"]==1024 and r["generator_exit"]==r["auditor_exit"]==0
                assert r["uncapped_exceptions"]==sum(r["histogram"][5:])
                packets[rel/f"part-{r['part']:04}.json"]=r
            count=sum(sum(r["histogram"]) for r in records)
            print(f"residues {batch}, {count} signed square visits",flush=True)
            publish(archive,packets,f"MO-364725: verify all-ground order-eleven residues {batch[0]} to {batch[-1]} by eights ({count} signed squares)")


if __name__=="__main__":
    main()
