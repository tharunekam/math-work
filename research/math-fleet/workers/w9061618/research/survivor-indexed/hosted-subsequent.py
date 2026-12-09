"""Run a resumable phase of the kernel-checked eighth or ninth pruned layer."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("source",type=Path)
p.add_argument("kernel",type=Path)
p.add_argument("rank",type=int,choices=[8,9])
p.add_argument("phase",choices=["banks","page","join","semantic","frontier"])
p.add_argument("--shard",type=int)
p.add_argument("--commit",required=True)
args=p.parse_args()
src=args.source.resolve(); code=src/"survivor-indexed"
kernel=args.kernel.resolve(); root=Path("proof").resolve()
stage=root/"stage";base=root/"base"
def run(*argv):subprocess.run(list(map(str,argv)),check=True)
def py(path,*argv):run(sys.executable,path,*argv)
def check(plan):
    shutil.copyfile(stage/(plan+"-plan.json"),stage/f"indexed-rank-{args.rank}.json")
    py(src/"check-indexed-layer.py",kernel,stage,base,args.rank,"--resume","--memory-retries",2)
    shutil.copyfile(stage/f"indexed-rank-{args.rank}-receipt.json",stage/(plan+"-receipt.json"))
if args.phase=="banks":
    data=root/"data"
    root.mkdir(exist_ok=True)
    original=src/"w632-original-enumerate.mjs"
    run("node",code/"make-seven.mjs",original,src/"census-indexed"/"rank-6-witnesses.json.gz",data)
    for rank in range(8,args.rank+1):
        run("node",code/"make-next.mjs",original,data/f"rank-{rank-1}.json",rank,data)
        observed=json.loads((data/f"generation-{rank}.json").read_bytes())
        expected=json.loads((code/f"generation-{rank}.json").read_bytes())
        assert observed==expected,(rank,observed,expected)
    py(code/"build-subsequent.py",src/"make-indexed-layer.py",data,stage,args.rank,"--shards",8)
    py(src/"replay-census-closure.py",kernel,src,base,"--depth",1,"--source-commit",args.commit)
    py(code/"check-core.py",kernel,src,base,"--commit",args.commit)
    check("banks")
elif args.phase=="page":
    assert args.shard is not None
    check(f"page-{args.shard}")
    py(code/"shard-packet.py","pack",stage,f"page-{args.shard}.zip",args.shard,"--commit",args.commit)
elif args.phase=="join":
    for index in range(8):
        archive=Path("shards")/f"page-{index}.zip"
        py(code/"shard-packet.py","restore",stage,archive,index,"--commit",args.commit)
    check("geometric-join")
elif args.phase=="semantic":
    py(code/"check-safety.py",kernel,src,base,"--commit",args.commit)
    check("semantic-join")
else:
    py(code/"check-frontier.py",kernel,src,base,"--commit",args.commit)
