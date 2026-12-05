"""Preflight the exact checksum, independent-check, split and object-authentication steps."""
from pathlib import Path
import hashlib,json,shutil,subprocess,tempfile,tarfile,zipfile,io,re
import yaml
D=Path(__file__).resolve().parent;S=D.parent;R=S.parent
sha=lambda b:hashlib.sha256(b).hexdigest()
inputs=(D/'three-sources.sha256').read_text();workflow=D/'three-new.yml';cfg=yaml.safe_load(workflow.read_text())
assert cfg['permissions']=={'contents':'read','actions':'read'}
assert len(cfg['jobs'])==1;steps=cfg['jobs']['kernel']['steps'];assert len(steps)==6
command=steps[2]['run'];assert ('cat "$p"/kernel-receipts/strong-child-47513139978-parts/part-*.bin > "$z"') in command
records=[]
with tempfile.TemporaryDirectory() as t:
    temp=Path(t);p=temp/'evidence/research/math-fleet/audits/20261205-w117-frontier6';s=p/'stronger-trees';n=s/'second-round';u=s/'shared-units';f=temp/'evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf';f.parent.mkdir(parents=True);shutil.copyfile(R/'input/inputs/formula.cnf',f)
    for l in inputs.splitlines():
        h,path=l.split();local=R/path.replace('stronger-trees/','strengthened/').replace('bit-propagation/','fast-propagation/')
        raw=local.read_bytes();assert sha(raw)==h
        dest=p/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw);records.append(dict(path=path,sha256=h,git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+bytes(1)+raw).hexdigest()))
    (n/'three-sources.sha256').write_text(inputs);(temp/'formal').mkdir()
    script=command[:command.index('git -C evidence rev-parse HEAD')];result=subprocess.run(['bash','-c',script],cwd=temp,capture_output=True,text=True,check=True)
    check=(temp/'receipts/factored-sources.json').read_bytes();assert check==(D/'portable-stage-manifest.json').read_bytes()
    controls=command[command.index("python3 - <<\x27PYMODS\x27"):];subprocess.run(['bash','-c',controls],check=True,cwd=temp)
    mods=(temp/'receipts/modules.txt').read_text().splitlines();assert len(mods)==len(set(mods))==85
    z=(R/'remote-receipts/strong-child-47513139978.zip').read_bytes();assert sha(z)=='c4c6fbd8ec21e270f2d433494bd7ebcf153c88803dc61c58b981f11163de4224'
    expected=['1818330f7b47f09acad552fdeab9356fe8306fb8b86b42e1fae7add6e8f5555a','7e304592916f8c19c96f3dd2da29758605be1f7df360d2a8b03c0d1b9e7afb2f','ee138c49e1077fca64b3f0d1b4a4ddab7bd33533a91e3620bda2061f4bbc8d7c']
    zz=zipfile.ZipFile(io.BytesIO(z));bundle='exact-kernel-sources-and-objects.tar.gz'
    with tarfile.open(fileobj=io.BytesIO(zz.read(bundle)),mode='r:gz') as t:
        members={m.name.rsplit('/',1)[-1]:m for m in t.getmembers()}
        got=[sha(t.extractfile(members[k+'.olean']).read()) for k in ['KernelBridge','ResidualCases','SparseCore']]
    assert got==expected
    (D/'three-preflight.json').write_text(json.dumps(dict(verified=True,workflow_sha256=sha(workflow.read_bytes()),manifest_sha256=sha(check),original_formula_sha256=sha(f.read_bytes()),prior_canonical_archive_sha256=sha(z),canonical_objects=got,source_readback=records,modules=mods,raw_stdout=result.stdout),indent=2)+'\n')
    print(len(records),len(mods),sha(check))

