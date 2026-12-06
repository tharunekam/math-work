"""Preserve authenticated original source bytes from the eight earlier regional historical checks."""
from pathlib import Path
import hashlib,io,json,os,shutil,subprocess,sys,time,zipfile
repo='tharunekam/math-work';branch='research/math-fleet/aux-w117-frontier6'
packet=Path(__file__).resolve().parent;out=Path('verified').resolve();out.mkdir();spec=json.loads((packet/'sources.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
metadata=[]
for group in spec['certificate_scope']:
    a=group['artifact'];url=f"repos/{repo}/actions/artifacts/{a['id']}"
    meta=json.loads(subprocess.check_output(['gh','api',url]));assert meta['workflow_run']['id']==group['run'] and meta['digest']==a['digest']
    if group['head']:assert meta['workflow_run']['head_sha']==group['head']
    blob=subprocess.check_output(['gh','api',url+'/zip']);assert len(blob)==a['bytes']==meta['size_in_bytes'] and 'sha256:'+sha(blob)==a['digest']
    d=out/str(group['canonical']);d.mkdir(exist_ok=True)
    with zipfile.ZipFile(io.BytesIO(blob))as z:
        for leaf in group['children']:
            name=leaf['name'];assert Path(name).name==name;dest=d/name;assert not dest.exists();dest.write_bytes(z.read(name))
    metadata.append(dict(id=a['id'],digest=a['digest'],source_run=group['run'],source_head=meta['workflow_run']['head_sha'],bytes=len(blob)))
report=subprocess.check_output(['node',str(packet/'replay.cjs'),str(packet/'sources.json'),str(out)])
(out/'replay.json').write_bytes(report);(out/'original-archives.json').write_text(json.dumps(metadata,indent=2)+'\n')
work=Path('publisher').resolve();ref=Path('research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/regional-true-source-archive/checked')
for tries in range(15):
    subprocess.run(['git','fetch','--quiet','origin','refs/heads/'+branch],cwd=work,check=True);subprocess.run(['git','switch','--detach','FETCH_HEAD'],cwd=work,check=True,stdout=subprocess.DEVNULL)
    for file in sorted(out.rglob('*')):
        if file.is_file():
            dst=work/ref/file.relative_to(out);dst.parent.mkdir(exist_ok=True,parents=True)
            if dst.exists():assert sha(dst.read_bytes())==sha(file.read_bytes())
            else:shutil.copyfile(file,dst)
    subprocess.run(['git','add','--sparse','--',str(ref)],cwd=work,check=True)
    if subprocess.run(['git','diff','--cached','--quiet'],cwd=work).returncode==0:break
    subprocess.run(['git','-c','user.name=W117 source verification','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com','commit','-m','W117: preserve 56 original mathematical proof tapes after independent source replay'],cwd=work,check=True)
    push=subprocess.run(['git','push','origin','HEAD:refs/heads/'+branch],cwd=work,capture_output=True)
    if push.returncode==0:break
    if not any(s in push.stderr for s in [b'fetch first',b'non-fast-forward',b'stale info']):raise RuntimeError(push.stderr)
    time.sleep(min(12,tries+1))
else:raise RuntimeError('auxiliary branch update contention')
print('VERIFIED',json.loads(report)['files'],json.loads(report)['words'],subprocess.check_output(['git','rev-parse','HEAD'],cwd=work,text=True).strip(),flush=True)
