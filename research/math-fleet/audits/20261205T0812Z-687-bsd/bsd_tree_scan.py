"""Scan assigned historical Git tree IDs once for each of the three exact target names."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
try:
    import native_corrected as native
except ModuleNotFoundError:
    import native

ROOT=Path(__file__).resolve().parents[1]
DIR=Path(os.environ.get('BSD_AUDIT_DIR',str(ROOT/'immutable')))
CACHE=DIR/'alias-tree-evidence'
CACHE.mkdir(exist_ok=True)
NAMES=('Erdos687.erdos_687.parts.i','wp-birch-and-swinnerton-dyer-conjecture','WeierstrassCurve.Affine.NumberField.strongBSD')
native.TARGETS=NAMES
native.TAGS=tuple(b' '+t.encode()+b'.' for t in NAMES)
GIT_ENV={**os.environ,'GIT_NO_LAZY_FETCH':'1'}
def read_group(repo,ids):
    result={}
    args=['git','--git-dir',str(repo),'-c','core.deltaBaseCacheLimit=16m','cat-file','--batch']
    with subprocess.Popen(args,env=GIT_ENV,stdin=subprocess.PIPE,stdout=subprocess.PIPE)as proc:
        for oid in ids:
            proc.stdin.write((oid+'\n').encode());proc.stdin.flush()
            hdr=proc.stdout.readline().split()
            if hdr==[oid.encode(),b'missing']:continue
            if len(hdr)!=3 or hdr[:2]!=[oid.encode(),b'tree']:raise ValueError((oid,hdr))
            size=hdr[2];raw=proc.stdout.read(int(size))
            if len(raw)!=int(size) or proc.stdout.read(1)!=b'\n' or hashlib.sha1(b'tree '+size+b'\0'+raw).hexdigest()!=oid:
                raise ValueError(('invalid tree',oid))
            result[oid]=native.matches(raw,'tree')
        proc.stdin.close()
    return result


def checkpoint(path,result):
    if not result:return
    tmp=path.with_suffix('.tmp')
    with tmp.open('w')as out:
        for oid,matches in result.items():
            out.write(json.dumps([oid,matches],separators=(',',':'))+'\n')
            if matches:print('TARGET',oid,matches,flush=True)
    tmp.replace(path)


def main():
    a=argparse.ArgumentParser();a.add_argument('--nibbles',default='0123456789abcdef');a.add_argument('--jobs',type=int,default=1)
    a.add_argument('--group',type=int,default=192);a.add_argument('--local-only',action='store_true');a.add_argument('--local-repo',action='append',default=[])
    args=a.parse_args();manifest=json.loads((DIR/'bsd-trees.json').read_text())
    allids={oid for rows in manifest.values() for oid in rows if oid[0] in args.nibbles}
    known={j[0]for f in CACHE.glob('*.jsonl')for j in map(json.loads,f.open())}
    print('assigned',len(allids),'previously checked',len(allids&known),flush=True)
    todo=allids-known
    for repo in args.local_repo:
        p=Path(repo).resolve()
        out=subprocess.check_output(['git','--git-dir',str(p),'cat-file','--batch-all-objects','--batch-check=%(objectname) %(objecttype)'],env=GIT_ENV,stderr=subprocess.DEVNULL).decode().splitlines()
        avail=sorted({l[:40]for l in out if l.endswith(' tree')} &todo)
        print('existing local',p,'trees',len(avail),flush=True)
        for n in range(0,len(avail),96):
            group=avail[n:n+96];result=read_group(p,group)
            path=CACHE/('local-'+group[0]+'.jsonl')
            checkpoint(path,result);todo-=result.keys()
        print('verified from local',len(avail),'remaining',len(todo),flush=True)
    if args.local_only:return
    reserved=DIR/'alias-local-reserved.json'
    if reserved.exists():todo-=set(json.loads(reserved.read_text()))
    ids=sorted(todo)
    def work(start):
        group=ids[start:start+args.group]
        dest=CACHE/('git-'+args.nibbles+'-'+group[0]+'.jsonl')
        if dest.exists():return
        t=time.monotonic()
        try:
            r=native.inspect_group('tree',group)
            checkpoint(dest,r)
            print('group',start,'verified',len(r),'/',len(group),'elapsed',round(time.monotonic()-t,1),flush=True)
        except Exception as ex:print('unresolved group',start,str(ex)[:350],flush=True)
    with concurrent.futures.ThreadPoolExecutor(args.jobs)as ex:list(ex.map(work,range(0,len(ids),args.group)))
if __name__=='__main__':main()
