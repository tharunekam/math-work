"""Complete the remaining assigned ten-class simplices and retain each exact certificate."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from compact import P, simplex, verify
from complete_residual import improve
from pack_progress import open_fraction

BRANCH = "research/math-fleet/w160"
FOLDER = Path("research/math-fleet/workers/w160/vega16/ten")
RESULTS = FOLDER / "hosted-regions"

def git(repo,*args):
    return subprocess.run(["git","-C",str(repo),*args],text=True,check=True,
                          stdout=subprocess.PIPE).stdout.strip()

def publish(repo,sid,tree,stats):
    data = json.dumps({str(sid):tree},separators=(",",":"))+"\n"
    open_mass = open_fraction(tree)
    receipt = dict(root=sid,complete=open_mass==0,unresolved_volume=str(open_mass),
                   checked_leaves=stats[0],unresolved_leaves=stats[1],
                   policies=stats[2],paired_integer_checks=stats[3],
                   sha256=sha256(data.encode()).hexdigest(),scale=15360,
                   command=f"python compact.py hosted-regions/root-{sid}.json",
                   workflow=os.environ["GITHUB_RUN_ID"],source=os.environ["GITHUB_SHA"])
    for attempt in range(6):
        git(repo,"fetch","--quiet","--depth=1","origin","refs/heads/"+BRANCH)
        git(repo,"checkout","--quiet","--detach","FETCH_HEAD")
        dest=repo/RESULTS
        dest.mkdir(parents=True,exist_ok=True)
        packet=dest/f"root-{sid}.json"
        meta=dest/f"root-{sid}-receipt.json"
        if meta.exists() and Fraction(json.loads(meta.read_text())["unresolved_volume"])<=open_mass:
            return
        packet.write_text(data)
        meta.write_text(json.dumps(receipt,indent=2)+"\n")
        git(repo,"add",str(RESULTS/packet.name),str(RESULTS/meta.name))
        word="certify" if open_mass==0 else "refine"
        git(repo,"commit","--quiet","-m",
            f"Erdos128 W160: {word} ten-class simplex {sid}, {stats[3]} exact mixed bounds")
        pushed=subprocess.run(["git","-C",str(repo),"push","--quiet","origin","HEAD:refs/heads/"+BRANCH])
        if pushed.returncode==0:return
    raise RuntimeError("Unable to publish the checked certificate after six fresh branch reads")

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("shard",type=int,choices=[0,1])
    parser.add_argument("repo",type=Path)
    args=parser.parse_args()
    repo=args.repo.resolve()
    assigned=json.loads((P/"hosted-assignment.json").read_text())["roots"][args.shard::2]
    assert len(assigned)==len(set(assigned))
    initial=json.loads((P/"checkpoint-2.json").read_text())
    for sid in assigned:
        git(repo,"fetch","--quiet","--depth=1","origin","refs/heads/"+BRANCH)
        git(repo,"checkout","--quiet","--detach","FETCH_HEAD")
        old=initial.get(str(sid),{})
        packet=repo/RESULTS/f"root-{sid}.json"
        if packet.exists():
            prior=json.loads(packet.read_text())[str(sid)]
            if open_fraction(prior)<open_fraction(old):old=prior
        if open_fraction(old)==0:continue
        for attempt,(extra,budget) in enumerate([(4,65),(3,105)]):
            seed=883*sid+23+attempt*98233
            improved=improve(simplex(sid),old,0,seed,extra,budget)
            stats=verify(sid,improved)
            if open_fraction(improved)<open_fraction(old):
                publish(repo,sid,improved,stats)
                old=improved
            print(sid,attempt,stats,str(open_fraction(old)),flush=True)
            if not open_fraction(old):break

if __name__=="__main__":
    main()
