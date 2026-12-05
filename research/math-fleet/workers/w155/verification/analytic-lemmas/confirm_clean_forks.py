"""Verify that each published user fork revision has precisely its intended one-file diff."""
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
base=Path(__file__).resolve().parents[3]
refrepo=base/'lean-env/upstream'
leaves=[('tail','batch/w155-a093811-tail-bbb050f8','de9f1ab48cd94556fa86c70a00b87ff181a71896'),
        ('earlier','batch/w156-a093811-earlier-1d239067','0b7b1de7d11c4034be8fb3772ee5d4fc6269f05b')]
with TemporaryDirectory() as repo:
    def git(*args):
        return subprocess.check_output(['git','-C',repo,*args],timeout=120)
    git('init','-q','--bare')
    (Path(repo)/'objects/info/alternates').write_text(str(refrepo/'.git/objects')+'\n')
    git('remote','add','fork','https://github.com/tharunekam/open-math-agents.git')
    git('config','remote.fork.promisor','true')
    git('config','remote.fork.partialclonefilter','blob:none')
    git('fetch','--quiet','--filter=blob:none','--no-tags','--depth=2','fork',*['refs/heads/'+ref+':refs/heads/'+key for key,ref,_ in leaves])
    for key,ref,expected in leaves:
        source=base/('turn2/a093811-'+key)/'stage'
        d=json.loads((source/'clean-trees.json').read_text())
        head=git('rev-parse',key).decode().strip()
        assert head==expected
        assert git('rev-parse',head+'^').decode().strip()==d['base']
        assert git('rev-parse',head+'^{tree}').decode().strip()==d['tree']
        assert git('rev-parse',head+':proofs').decode().strip()==d['proofs_tree']
        assert git('rev-parse',head+':'+d['path']).decode().strip()==d['blob']
        assert git('diff','--no-renames','--name-status',d['base'],head)==('A\t'+d['path']+'\n').encode()
        content=git('show',head+':'+d['path'])
        assert content==(source/d['path']).read_bytes()
        assert hashlib.sha256(content).hexdigest()==d['sha256']
        report={**d,'ref':'refs/heads/'+ref,'commit':head,'diff':'A\t'+d['path'],'byte_identical':True}
        (source/'checked-clean-fork.json').write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps(report),flush=True)
