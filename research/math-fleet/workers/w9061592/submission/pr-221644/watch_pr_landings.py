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
    220832: ("proofs/Erdos28.erdos_28.R1.H1.R3.H1.R1.H4.lean",
             "49a5280747eafa06b4229d622b91ba08bbb42b0110be4192a5f7451a31108022"),
    220990: ("reductions/Erdos711.erdos_711.parts.i.R3.H2.R1.lean",
             "549a30f9ac5e993948a94a11ebc0f1b10dc6fe7112821a8d533fa8a1f721435a"),
    221393: ("reductions/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R2.lean",
             "a54caea3407e00502f54d2d7ad4695a818804dab2daf6181e3ae4cb1e0a4ead5"),
    221644: ("proofs/Erdos107.erdos_107.R2.H2.R1.H2.R1.H1.lean",
             "e8d5c76c61c46355954ae80ca3863ff7a0ab560e3170f0f8ba3861aed8f0dcc1")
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
