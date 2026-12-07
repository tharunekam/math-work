"""Record an exact canonical landing once, after independently hashing main's blob."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from watch_pr_landings import TARGETS

WORK_URL = 'https://github.com/tharunekam/math-work.git'
CANONICAL_URL = 'https://github.com/lefttosolve2/open-math-agents.git'
WORKERS = {
    220832: ('w9061583', None),
    220990: ('w9061592', 'Erdos107.erdos_107.R2.H2.R1.H2.R1.H1'),
    221393: ('w9061589', 'NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2'),
    221644: ('w9061592', 'Erdos107.erdos_107.R2.H2.R1.H2.R1.H1'),
}

def cmd(args, cwd, content=None):
    return subprocess.run(args,cwd=cwd,input=content,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,timeout=150,check=True).stdout

def git(cwd,*args,content=None):
    return cmd(['git',*args],cwd,content)

def now():
    return datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()

def record(pr, receipt, workdir):
    path,expected=TARGETS[pr]
    assert receipt['pr']==pr and receipt['path']==path
    w,task=WORKERS[pr]
    worker='research/math-fleet/'+w
    root=Path('research/math-fleet/workers')/w
    relative=root/'monitoring'/'canonical'/f'pr-{pr}.json'
    with tempfile.TemporaryDirectory(dir=workdir) as td:
        temp=Path(td)
        upstream=temp/'canonical.git'
        git(temp,'init','-q','--bare',str(upstream))
        git(upstream,'fetch','-q','--depth=1','--filter=blob:none',CANONICAL_URL,'refs/heads/main')
        # Configure the promisor remote used to retrieve the exact object.
        git(upstream,'remote','add','origin',CANONICAL_URL)
        git(upstream,'config','remote.origin.promisor','true')
        git(upstream,'config','remote.origin.partialclonefilter','blob:none')
        main=git(upstream,'rev-parse','FETCH_HEAD').decode().strip()
        entry=git(upstream,'ls-tree',main,'--',path).decode().split()
        if len(entry)!=4 or entry[1]!='blob' or entry[3]!=path:
            raise ValueError('canonical path absent')
        blob=entry[2]
        if hashlib.sha256(git(upstream,'cat-file','blob',blob)).hexdigest()!=expected:
            raise ValueError('canonical source hash differs')
        wc=temp/'worker'
        git(temp,'clone','-q','--depth=1','--filter=blob:none','--no-checkout','--single-branch',
            '--branch',worker,WORK_URL,str(wc))
        git(wc,'sparse-checkout','init','--no-cone')
        git(wc,'sparse-checkout','set','--no-cone','--stdin',
            content=(f'/{root}/STATE.json\n/{relative}\n').encode())
        git(wc,'checkout','-q',worker)
        dest=wc/relative
        if dest.exists():
            found=json.loads(dest.read_bytes())
            if found.get('canonical_sha256')!=expected: raise ValueError('different existing record')
            return git(wc,'rev-parse','HEAD').decode().strip()
        base=git(wc,'rev-parse','HEAD').decode().strip()
        rec=dict(receipt,verified_at=now(),upstream_main=main,canonical_blob=blob,
                 canonical_sha256=expected,pr_url=f'https://github.com/lefttosolve2/open-math-agents/pull/{pr}')
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_text(json.dumps(rec,indent=2)+'\n')
        paths=[str(relative)]
        # The ready parent of W559 has a separate owner and verified child. Its
        # independently observed landing is retained on the reporting worker.
        if pr!=220990:
            statefile=wc/root/'STATE.json'
            state=json.loads(statefile.read_bytes())
            if state.get('status') in ('SUBMITTED','MERGED'):
                state.update(status='MERGED',updated_at=now(),canonical_landing=rec)
                statefile.write_text(json.dumps(state,indent=2,ensure_ascii=False)+'\n')
                paths.append(str(root/'STATE.json'))
        git(wc,'add','--sparse',*paths)
        git(wc,'-c','user.name=tharunekam','-c','user.email=tharunekam@users.noreply.github.com',
            'commit','-qm',f'Record byte-exact canonical landing of upstream proof PR {pr}')
        refs=[f'HEAD:refs/heads/{worker}']
        lease=[]
        if task:
            target='refs/heads/research/lefttosolve/'+task
            lease=[f'--force-with-lease={target}:{base}']
            refs.append('HEAD:'+target)
        commit=git(wc,'rev-parse','HEAD').decode().strip()
        git(wc,'push','-q','--atomic',*lease,'origin',*refs)
        assert git(wc,'ls-remote','origin','refs/heads/'+worker).decode().split()[0]==commit
        return commit

def main(source,workdir):
    source,workdir=Path(source),Path(workdir)
    workdir.mkdir(parents=True,exist_ok=True)
    while True:
        for pr in TARGETS:
            receipt=source/f'{pr}-canonical.json'
            saved=workdir/f'{pr}-archived.json'
            if not receipt.exists() or saved.exists():continue
            try:
                sha=record(pr,json.loads(receipt.read_bytes()),workdir)
                tmp=workdir/f'{pr}.new'
                tmp.write_text(json.dumps({'pr':pr,'research_commit':sha,'recorded':now()})+'\n')
                os.replace(tmp,saved)
            except (OSError,ValueError,KeyError,AssertionError,subprocess.SubprocessError) as err:
                (workdir/f'{pr}-retry.log').write_text(now()+' '+str(type(err).__name__)+'\n')
        if all((workdir/f'{n}-archived.json').exists() for n in TARGETS):break
        time.sleep(300)

if __name__=='__main__':
    main(sys.argv[1],sys.argv[2])
