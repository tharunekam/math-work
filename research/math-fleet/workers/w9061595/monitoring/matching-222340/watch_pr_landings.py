"""Observe submitted Lean blobs until their exact canonical disposition."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

TARGETS = {
    222340: ("reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean",
             "8196f829be771c411d14a7a33a28e589f9403f89aaedbaa6d8bfe6a2849e3d9b"),
}
REPOSITORY = "lefttosolve2/open-math-agents"
def run(args,**kwargs):
    return subprocess.run(args,check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                          timeout=65,**kwargs).stdout
def now():
    return datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()

def main(directory,delay):
    directory=Path(directory).resolve()
    directory.mkdir(exist_ok=True,parents=True)
    repo=directory/'upstream.git'
    if not repo.exists():
        run(['git','init','-q','--bare',str(repo)])
        run(['git','-C',str(repo),'remote','add','origin',f'https://github.com/{REPOSITORY}.git'])
        run(['git','-C',str(repo),'config','remote.origin.promisor','true'])
        run(['git','-C',str(repo),'config','remote.origin.partialclonefilter','blob:none'])
    def git(*args):return run(['git','-C',str(repo),*args])
    while not all((directory/f'{n}-canonical.json').exists() for n in TARGETS):
        try:
            evidence={}
            git('fetch','-q','--no-tags','--depth=1','--filter=blob:none','origin','refs/heads/main')
            base=git('rev-parse','FETCH_HEAD').decode().strip()
            for n,(path,expected) in TARGETS.items():
                found=git('ls-tree',base,'--',path).decode().strip()
                info={'pr':n,'checked_at':now(),'upstream':base,'path':path,
                      'expected_sha256':expected,'canonical_blob':None}
                if found:
                    blob=found.split()[2]
                    digest=hashlib.sha256(git('cat-file','blob',blob)).hexdigest()
                    info.update(canonical_blob=blob,canonical_sha256=digest)
                try:
                    response=json.loads(run(['gh','api',f'repos/{REPOSITORY}/pulls/{n}']))
                    info.update(pr_state=response['state'],merged_at=response['merged_at'],
                                review_comments=response['review_comments'],head=response['head']['sha'])
                except (OSError,subprocess.SubprocessError,KeyError,ValueError):
                    pass
                if info.get('canonical_sha256')==expected:
                    dest=directory/f'{n}-canonical.json'
                    if not dest.exists():dest.write_text(json.dumps(info,indent=2)+'\n')
                evidence[n]=info
            temp=directory/'latest.new'
            temp.write_text(json.dumps(evidence,indent=2)+'\n')
            os.replace(temp,directory/'latest.json')
        except (OSError,subprocess.SubprocessError,ValueError) as error:
            (directory/'latest-error.txt').write_text(now()+' '+type(error).__name__+'\n')
        if all((directory/f'{n}-canonical.json').exists() for n in TARGETS):break
        time.sleep(delay)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('directory')
    parser.add_argument('--interval',type=int,default=300)
    args=parser.parse_args();main(args.directory,max(args.interval,60))
