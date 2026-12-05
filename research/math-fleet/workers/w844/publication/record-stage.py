"""Construct one identical clean Git commit on every checker, and publish its identity."""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

def git(*args, env=None):
    return subprocess.check_output(['git','-C','canonical',*args],env=env).decode().strip()

work=Path('work')/os.environ['WORKER']
spec=json.loads((work/'publication/first-stage.json').read_text())
assert git('rev-parse','HEAD')==spec['base']
for path, expected in spec['blobs'].items():
    src=work/path
    dest=Path('canonical')/path
    dest.parent.mkdir(parents=True,exist_ok=True)
    assert not dest.exists(),path
    shutil.copyfile(src,dest)
    assert git('hash-object',path)==expected
git('add','--sparse','--',*spec['blobs'])
git('diff','--cached','--check')
assert sorted(git('diff','--cached','--name-only').splitlines())==sorted(spec['blobs'])
env=dict(os.environ,GIT_AUTHOR_NAME='github-actions[bot]',GIT_COMMITTER_NAME='github-actions[bot]',
         GIT_AUTHOR_EMAIL='41898282+github-actions[bot]@users.noreply.github.com',
         GIT_COMMITTER_EMAIL='41898282+github-actions[bot]@users.noreply.github.com',
         GIT_AUTHOR_DATE=spec['time'],GIT_COMMITTER_DATE=spec['time'])
git('commit','-qm',spec['message'],env=env)
head=git('rev-parse','HEAD')
assert git('rev-parse','HEAD^')==spec['base']
record={**spec,'clean':head,'tree':git('rev-parse','HEAD^{tree}'),'proofs_tree':git('rev-parse','HEAD:proofs'),
        'reductions_tree':git('rev-parse','HEAD:reductions'),'clean_commit':git('cat-file','commit',head)+'\n'}
file='research/math-fleet/workers/w844/publication/first-stage-'+head+'.json'
cli=['gh','api','repos/'+os.environ['GITHUB_REPOSITORY']+'/contents/'+file]
apply={'branch':'research/math-fleet/w844','message':'A247824: preserve complete Git identity of the exact three-file clean submission',
       'content':base64.b64encode((json.dumps(record,indent=2)+'\n').encode()).decode()}
resp=subprocess.run(cli+['--method','PUT','--input','-'],input=json.dumps(apply),text=True,capture_output=True)
if resp.returncode:
    read=subprocess.check_output(cli+['--method','GET','-f','ref=research/math-fleet/w844','--jq','.content'],text=True)
    assert json.loads(base64.b64decode(read))==record, resp.stderr[-350:]
print('CLEAN',head,'BRANCH',spec['branch'])
permission=subprocess.run(['gh','api','repos/tharunekam/open-math-agents','--jq','.permissions.push'],text=True,capture_output=True)
if permission.stdout.strip()=='true':
    ref='refs/heads/'+spec['branch']
    remote='https://github.com/tharunekam/open-math-agents.git'
    observed=git('ls-remote','--heads',remote,ref)
    if not observed:
        subprocess.run(['git','-C','canonical','-c','credential.helper=!gh auth git-credential','push',
                        '--force-with-lease='+ref+':',remote,'HEAD:'+ref],check=True)
    assert git('ls-remote','--heads',remote,ref).split()[0]==head
