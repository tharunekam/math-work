"""Verify and immediately publish the unarchived W114 positive catalogue ranges."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from audit_kernel_archives import inspect
from catalogue import CATALOGUE, GZIP_BLOB, ROOT, ROOT_BLOB, checked_bytes, WRAPPERS

BRANCH = "refs/heads/research/math-fleet/w406"
WORKER = Path("research/math-fleet/workers/w406/positive")
RECEIPTS = WORKER / "receipts"

def git(repo, *args, check=True):
    return subprocess.run(["git","-C",str(repo),*map(str,args)],check=check,text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

def sync(pub):
    git(pub,"fetch","--quiet","--depth=1","origin",BRANCH)
    git(pub,"checkout","--quiet","--detach","FETCH_HEAD")

def validate(path, records, first, last):
    next_row=first
    for a,b,_ in inspect(path,records):
        if a!=next_row:
            raise ValueError(f"{path}: missing or overlapping row {next_row}")
        next_row=b+1
    if next_row!=last+1:
        raise ValueError(f"{path}: ends at {next_row-1}, expected {last}")

def publish(pub, name, raw, message, verify):
    for _ in range(6):
        sync(pub)
        dest=pub/RECEIPTS/name
        if dest.exists():
            verify(dest)
            return
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(raw)
        verify(dest)
        git(pub,"add","--sparse","--",RECEIPTS/name)
        git(pub,"commit","-m",message)
        outcome=git(pub,"push","origin","HEAD:"+BRANCH,check=False)
        if outcome.returncode==0:
            return
    raise RuntimeError(f"concurrent updates prevented archive of {name}")

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace",type=Path)
    args=parser.parse_args()
    top=args.workspace.resolve()
    sources=top/"continuation"/WORKER
    evidence=top/"evidence"
    legacy=top/"legacy"/WORKER
    native=top/"native"
    modules=native/"compact"
    results=native/"results"
    results.mkdir(exist_ok=True,parents=True)
    original=native/"original/MathFleet/W406"
    original.mkdir(exist_ok=True,parents=True)
    for name in ("ProofSort.lean","PositiveNat.lean"):
        shutil.copyfile(legacy/name,original/name)
    source=(legacy/"PositiveSamples.lean").read_text()
    marker="private def factors47"
    if source.count(marker)!=1:
        raise ValueError("cannot isolate the immutable W114 classifier")
    (original/"CatalogueCore.lean").write_text(source.partition(marker)[0].rstrip()+"\n"+WRAPPERS)
    records=[json.loads(checked_bytes(evidence/ROOT,ROOT_BLOB))["root"],
             *(json.loads(line) for line in gzip.decompress(checked_bytes(evidence/CATALOGUE,GZIP_BLOB)).splitlines())]
    if len(records)!=3973:
        raise ValueError("unexpected number of archived W114 rows")

    def python(name,*arguments,check=True,stdout=None):
        return subprocess.run([sys.executable,str(sources/name),*map(str,arguments)],check=check,stdout=stdout)
    python("compact_stage.py",native/"original",modules)
    pub=top/"publisher"
    git(top/"continuation","worktree","add","--quiet","--detach",pub,"HEAD")
    git(pub,"config","user.name","math-fleet Lean checker")
    git(pub,"config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
    failed=[]
    for first in range(2816,3973,128):
        last=min(first+127,3972)
        name=f"combined-kernel-{first:05d}-{last:05d}.tar.gz"
        sync(pub)
        remote=pub/RECEIPTS/name
        if remote.exists():
            validate(remote,records,first,last)
            print(f"reused independently verified rows {first}..{last}",flush=True)
            continue
        rc=python("kernel_inventory.py",evidence,modules,results,"--compact-sort","--first",first,
                  "--last",last,"--group",16,"--memory",2000,"--single-memory",3200,check=False).returncode
        if rc:
            failed.append([first,last,rc])
            continue
        archive=native/name
        python("pack_kernel_range.py",results,modules,first,last,archive)
        publish(pub,name,archive.read_bytes(),f"Erdos1052–43: certify exact rows {first} through {last}; 0 sorry",
                lambda p:validate(p,records,first,last))
    if failed:
        raise RuntimeError(f"kernel verification failed for {failed}")
    sync(pub)
    audit=native/"combined-kernel-complete.json"
    with audit.open("w") as out:
        python("audit_kernel_archives.py",pub/RECEIPTS,evidence,stdout=out)
    def validate_summary(path):
        val=json.loads(path.read_text())
        if (val["covered_rows"],val["empty_axiom_reports"],val["ordered_successors"],
                val["priced_rows"],val["terminal_rows"])!=(3973,3973,8935,3268,705):
            raise ValueError("unexpected complete W114 certificate totals")
    publish(pub,audit.name,audit.read_bytes(),
            "Erdos1052–43: finish all 3973 kernel-checked rows and 8935 ordered successors; 0 sorry",validate_summary)
    print(audit.read_text(),flush=True)
if __name__=="__main__":
    main()
