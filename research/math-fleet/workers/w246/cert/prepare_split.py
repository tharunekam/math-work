"""Run the canonical linter on all three exact files and bind the verifier matrix."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,json,subprocess,sys,os
from encoder import TARGET
here=Path(__file__).resolve().parent
root=here.parent
project=here/'split'
parent=TARGET.rsplit('.',1)[0]
base='f97ead2fcafe1e6643ad7760676cbe567e7fb1a4'
with TemporaryDirectory(dir=here) as scratch:
    ws=Path(scratch)
    for folder in ['tools','data','proofs','reductions']:(ws/folder).mkdir()
    (ws/'tools/lint.py').symlink_to(root/'upstream-official-lint.py')
    cat=os.memfd_create('w246-lint-catalog')
    with os.fdopen(os.dup(cat),'wb') as f: f.write(gzip.decompress((root/'w140-h4-r1-h1/opt/canonical-catalog.json.gz').read_bytes()))
    (ws/'data/catalog.json').symlink_to('/proc/'+str(os.getpid())+'/fd/'+str(cat))
    (ws/'reductions'/(parent+'.lean')).symlink_to(here/'canonical-reduction.lean')
    files=sorted(project.glob('*/*.lean'))
    assert len(files)==3
    for file in files:(ws/file.relative_to(project)).symlink_to(file)
    for file in files:
        rel=file.relative_to(project)
        r=subprocess.run([sys.executable,'-I','tools/lint.py',str(rel),'data/catalog.json'],cwd=ws,capture_output=True)
        if not r.stdout: raise ValueError(r.stderr.decode())
        j=json.loads(r.stdout)
        print(rel,file.stat().st_size,j.get('errors'))
        assert r.returncode==0 and j['ok'] and not j['errors'] and file.stat().st_size<=524288
        (project/(file.stem+'.lint.json')).write_bytes(r.stdout)
wf=(root/'root-h1/split/w126-h1-split.yml').read_text()
old='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H1'
def qualified(t):
    p,h=t.rsplit('.',1)
    return 'OMA.R_'+p.replace('.','_')+'.'+h
for x,y in [('Check both geometric cases of Erdős 107 H1','Check both orientations of (6, 8, 10) for Erdős 107 H2'),
            (qualified(old+'.R1.H1'),qualified(TARGET+'.R1.H1')),(qualified(old+'.R1.H2'),qualified(TARGET+'.R1.H2')),
            (qualified(old),qualified(TARGET)),(old,TARGET),('w126','w246'),('erdos107-h1/split','split'),
            ('w246-h1-split','w246-h2-split'),('c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f',base)]:
    assert x in wf,x
    wf=wf.replace(x,y)
guard='          mkdir -p result canonical/proofs canonical/reductions'
wf=wf.replace(guard,guard+f'''
          parent="reductions/{parent}.lean"
          test "$(git -C canonical rev-parse "HEAD:$parent")" = cd54fd00d3bd3436a560df5b6d2f69d7e9cbec06
          test "$(git -C canonical hash-object "$parent")" = cd54fd00d3bd3436a560df5b6d2f69d7e9cbec06
          test "$(sha256sum canonical/tools/check.sh | cut -d' ' -f1)" = 28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf''')
(here/'w246-h2-split.yml').write_text(wf)
