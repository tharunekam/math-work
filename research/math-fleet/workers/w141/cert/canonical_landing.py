"""Locate the canonical commit where the W141 source first appears on the main first-parent chain."""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess

REPO='lefttosolve2/open-math-agents'
ID='Erdos64.erdos_64.R4.H1.R1.H1.R1.H1'
TARGET='proofs/'+ID+'.lean'
BLOB='2745b3db942582a735056c3becf01ca8dd119faf'
DIGEST='7b250e8625be9c1c7944151220f7e6f6f32be26a4171fbccaa6f67ae10ac13a3'
REF='refs/w141-verified/landing'
FORK='tharunekam/open-math-agents'
FORK_BRANCH='research/w141-erdos64-c8-7b250e86'
FORK_HEAD='c504ba8a3d4a2d725bc887fae21e1cde8b7d1648'
FORK_PARENT='f61638d5910b0c47953d1698dec971ded026dd33'


def git(cache,*args):
    result=subprocess.run(['git','-C',str(cache),'-c','gc.auto=0',*args],capture_output=True,timeout=55)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors='replace')[-1600:])
    return result.stdout


def canonical(cache, *, fork_check=False):
    repo,branch=(FORK,FORK_BRANCH) if fork_check else (REPO,'main')
    address=git(cache,'remote','get-url','origin').decode().rstrip('/\n')
    if not (address.endswith('/'+repo) or address.endswith('/'+repo+'.git')):
        raise ValueError('canonical remote differs')
    def sync(depth):
        git(cache,'fetch','--quiet','--no-tags','--no-write-fetch-head','--depth='+str(depth),
            '--filter=tree:0','origin','+refs/heads/'+branch+':'+REF)
        return git(cache,'rev-parse',REF).decode().strip()
    def entry(commit):
        listing=git(cache,'ls-tree','-z',commit,'--',TARGET)
        if not listing:return None
        meta,sep,path=listing.rstrip(b'\x00').partition(b'\t')
        mode,kind,blob=meta.decode().split()
        if (mode,kind,sep,path)!=('100644','blob',b'\t',TARGET.encode()):
            raise ValueError('unexpected canonical proof tree entry')
        return blob
    tip=sync(4);start=tip
    if fork_check and tip!=FORK_HEAD:raise ValueError('published fork head changed')
    current=entry(tip)
    if current is None:return {'status':'absent','canonical_head':tip}
    if current!=BLOB:return {'status':'different_source','canonical_head':tip,'blob':current}
    source=git(cache,'cat-file','blob',BLOB)
    if sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()!=BLOB or sha256(source).hexdigest()!=DIGEST:
        raise ValueError('canonical proof content differs')
    for depth in (4,16,64,256,1024,4096):
        if depth!=4:
            # Keep the original immutable tip even if canonical main advanced.
            git(cache,'fetch','--quiet','--no-tags','--no-write-fetch-head','--depth='+str(depth),'--filter=tree:0','origin',start)
        ancestors=git(cache,'rev-list','--first-parent','--max-count='+str(depth),start).decode().splitlines()
        if len(ancestors)<2 or entry(ancestors[-1])==BLOB:continue
        lo,hi=0,len(ancestors)-1
        while hi-lo>1:
            mid=(lo+hi)//2
            if entry(ancestors[mid])==BLOB:lo=mid
            else:hi=mid
        added,parent=ancestors[lo],ancestors[hi]
        parents=git(cache,'show','-s','--format=%P',added).decode().split()
        if not parents or parents[0]!=parent or entry(added)!=BLOB or entry(parent) is not None:
            raise ValueError('the exact source was not newly added at this first-parent transition')
        if fork_check:
            if added!=FORK_HEAD or parents!=[FORK_PARENT]:raise ValueError('fork parent differs')
            return {'status':'exact_fork_addition','head':FORK_HEAD,'first_parent':FORK_PARENT,'source_sha256':DIGEST,'blob':BLOB,'added_path':TARGET}
        return {'status':'merged','canonical_head':start,'merge_commit':added,'merge_url':f'https://github.com/{REPO}/commit/{added}',
                'source_sha256':DIGEST,'blob':BLOB,'added_path':TARGET,'parents':parents,'first_parent':parent,
                'first_parent_path_absent':True,'commit_message':git(cache,'show','-s','--format=%B',added).decode().strip()}
    return {'status':'canonical_blob_present','canonical_head':start,'source_sha256':DIGEST,'blob':BLOB}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('cache',type=Path);p.add_argument('--check-fork',action='store_true');args=p.parse_args()
    print(json.dumps(canonical(args.cache,fork_check=args.check_fork),indent=2))
