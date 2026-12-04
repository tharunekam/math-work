"""Compile a shard of geometric leaf modules, or link all verified shards."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

ROOT=Path(__file__).resolve().parent.parent
PACKET=ROOT.parent
ARCHIVE='918544936a3ccff5bcd608a64afc7400215789974a40584b8710b625a996ed0a'

def extract(directory):
    snapshot=PACKET/'sat-certified-tree.tar.xz'
    if hashlib.sha256(snapshot.read_bytes()).hexdigest()!=ARCHIVE:
        raise ValueError('Archive SHA-256 mismatch')
    with tarfile.open(snapshot) as tar:
        members=[m for m in tar if m.isfile() and '/sat/split-tree/' in m.name]
        for m in members:
            with tar.extractfile(m) as src,(directory/Path(m.name).name).open('wb') as dst:
                shutil.copyfileobj(src,dst)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['leaf','link']);p.add_argument('lean',type=Path)
    p.add_argument('work',type=Path);p.add_argument('--shard',type=int);p.add_argument('--shards',type=int,default=12)
    p.add_argument('--artifacts',type=Path)
    a=p.parse_args();work=a.work.resolve(); work.mkdir(parents=True,exist_ok=True)
    tree=work/'tree';tree.mkdir(exist_ok=True);extract(tree)
    build=work/'build';build.mkdir(exist_ok=True);receipts=work/'receipts';receipts.mkdir(exist_ok=True)
    if a.mode=='leaf':
        nodes=json.loads((tree/'TREE.json').read_bytes())['nodes']
        ids=[k for k,v in nodes.items() if v['status']=='solved']
        if len(ids)!=150 or not 0<=a.shard<a.shards:raise ValueError('Invalid partition')
        ids.sort(key=lambda n:(-(tree/(n+'-core.lrat')).stat().st_size,n))
        cmd=[sys.executable,str(ROOT/'rup/verify_semantic.py'),str(tree),str(a.lean.resolve()),str(build),str(receipts)]
        for n in ids[a.shard::a.shards]:
            cmd.extend(['--node',n])
        subprocess.run(cmd,check=True)
    else:
        groups=sorted(a.artifacts.glob('w40-geometry-leaves-*'))
        if len(groups)!=a.shards:raise ValueError('Missing artifact shard')
        for src in groups:
            for folder,dest in [('build',build),('receipts',receipts)]:
                for path in (src/folder).iterdir():
                    target=dest/path.name
                    if target.exists():
                        if path.name.startswith('W40SemanticBase') and target.read_bytes()!=path.read_bytes():
                            raise ValueError('Inconsistent shared base module')
                        if not (path.name.startswith('W40SemanticBase') or path.name.startswith('base')):
                            raise ValueError('Repeated leaf artifact')
                    else:shutil.copyfile(path,target)
        subprocess.run([sys.executable,str(ROOT/'assembly/compile_complete.py'),str(tree/'TREE.json'),
                        str(a.lean.resolve()),str(build),str(receipts),'--standalone'],check=True)

if __name__=='__main__':
    main()
