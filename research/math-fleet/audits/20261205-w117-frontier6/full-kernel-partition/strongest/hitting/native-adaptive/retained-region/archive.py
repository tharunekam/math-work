"""Package every checked proof byte and commit it only to the auxiliary worker branch."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import time

REPO='tharunekam/math-work'
BRANCH='research/math-fleet/aux-w117-frontier6'
DEST=Path('research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/retained-region/checked')
def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''): h.update(b)
    return h.hexdigest()
def run(*args,cwd=None,strict=True):
    return subprocess.run(args,cwd=cwd,check=strict,capture_output=True)
def pack(source,output):
    output.mkdir(parents=True,exist_ok=True)
    data=json.loads((source/'final.json').read_bytes());case=data['id'];name='canonical-'+str(case)+'.u16.gz'
    paths=[source/'final.json',source/name] if data['complete'] else [source/'final.json',source/'nodes.jsonl',*sorted((source/'pieces').glob('*.u16.gz'))]
    temporary=output.parent/('original-case-'+str(case)+'.tar')
    with tarfile.open(temporary,'w') as tar:
        for p in paths:tar.add(p,arcname=p.relative_to(source),recursive=False)
    parts=[]
    with temporary.open('rb') as f:
        while b:=f.read(8*1024*1024):
            p=output/('source-%03d.tar.part'%len(parts));p.write_bytes(b)
            parts.append(dict(file=p.name,bytes=len(b),sha256=sha(p)))
    manifest=dict(source_run=os.environ['GITHUB_RUN_ID'],source_head=os.environ['GITHUB_SHA'],canonical_id=case,
                  complete=data['complete'],counts=data['counts'],remaining_count=len(data['remaining']),
                  original_sha256=data['original_sha256'],roster_sha256=data['roster_sha256'],
                  original_guard=data['guard'],packed_files=len(paths),tar_sha256=sha(temporary),
                  parts=parts,whole=data.get('whole'),prior1713=data['past_1713_reconstruction'],whole_H4_proved=False)
    (output/'archive.json').write_text(json.dumps(manifest,indent=2)+'\n');temporary.unlink()
def publish(repository,output):
    md=json.loads((output/'archive.json').read_bytes());asset=os.environ['ASSET_ID'];base=f'repos/{REPO}/actions/artifacts/{asset}'
    a=json.loads(run('gh','api',base).stdout);expected='W117-retained-original-'+str(md['canonical_id'])+'-attempt-'+os.environ['GITHUB_RUN_ATTEMPT']
    assert not a['expired'] and a['name']==expected and a['workflow_run']['head_sha']==md['source_head']
    assert a['workflow_run']['id']==int(md['source_run'])
    digest=a['digest'].removeprefix('sha256:');assert digest==os.environ['ASSET_DIGEST'].removeprefix('sha256:')
    official=output.parent/'validated-upload.zip'
    with official.open('wb') as f:subprocess.run(['gh','api',base+'/zip'],stdout=f,check=True)
    assert official.stat().st_size==a['size_in_bytes'] and sha(official)==digest
    receipt=dict(id=a['id'],name=a['name'],digest=a['digest'],size=a['size_in_bytes'],source_head=md['source_head'],run=md['source_run'])
    (output/'official-artifact.json').write_text(json.dumps(receipt,indent=2)+'\n')
    dst=DEST/md['source_run']/str(md['canonical_id'])/('attempt-'+os.environ['GITHUB_RUN_ATTEMPT'])
    for attempt in range(12):
        run('git','fetch','--quiet','origin','refs/heads/'+BRANCH,cwd=repository)
        run('git','switch','--detach','FETCH_HEAD',cwd=repository)
        directory=repository/dst;directory.mkdir(parents=True,exist_ok=True)
        for src in output.iterdir():
            if not src.is_file():continue
            target=directory/src.name
            if target.exists():
                if sha(target)!=sha(src):raise ValueError('inconsistent existing file '+str(target))
            else:shutil.copyfile(src,target)
        run('git','add','--sparse','--',str(dst),cwd=repository)
        if run('git','diff','--cached','--quiet',cwd=repository,strict=False).returncode==0:break
        msg=(f"W117 verify complete original canonical {md['canonical_id']} with {md['counts']['words']} AP ordinals" if md['complete'] else
             f"W117 preserve {md['counts']['words']} original case {md['canonical_id']} ordinals and all {md['remaining_count']} pending subtrees")
        run('git','-c','user.name=W117 original proof verifier','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com','commit','-m',msg,cwd=repository)
        pushed=run('git','push','origin','HEAD:refs/heads/'+BRANCH,cwd=repository,strict=False)
        if not pushed.returncode:break
        if not any(x in pushed.stderr for x in [b'non-fast-forward',b'fetch first',b'stale info']):raise RuntimeError(pushed.stderr)
        time.sleep(4+attempt)
    else:raise RuntimeError('repeated branch changes')
    print('Genuine source archive',md['canonical_id'],md['complete'],run('git','rev-parse','HEAD',cwd=repository).stdout.decode().strip(),flush=True)
if sys.argv[1]=='pack':pack(Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve())
elif sys.argv[1]=='publish':publish(Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve())
else:raise ValueError(sys.argv[1])
