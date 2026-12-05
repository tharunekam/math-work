"""Verify the W138 seven-file proof graph directly from six original checker archives."""
import argparse
import hashlib
import io
import json
import re
import zipfile
from pathlib import Path

ROOT = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1'
RED, INNER = ROOT + '.R1', ROOT + '.R1.H2.R1'
VERSION = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
FORMAL = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
STOCK = '28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf'
ORIGINAL_REDUCTIONS = {
    RED: '7a88b3c541d8557d0fbd8ba06c0f539b65775b502015225689eb87130788d289',
    INNER: '6d1779898c6b4a8ce634067abdb3d457373bb54ba59278b9222d09ea7de05889',
}
RED_ARCHIVE = (47502562821, 15927320452, '43ba040221bf64ea181e22991ff5ab82f44f08a3b137d4954d360add6f7b2c70')
LEAVES = {
    'ff': (RED+'.H1', 47502436332,15928414023,'81eec38614a9ac9db728a3bb5d96a7f625b826ec9319d14d552c71f93b1f1688'),
    'tf': (RED+'.H3', 47502436332,15929192139,'72b1b1804f4718743f1d4d604ea347eb879b0cff2d8c94b46245d47a26208246'),
    'tt': (RED+'.H4', 47502436332,15929364201,'d25857ed0777d2b74edf09f794d5ec9c2c93d402101d8cc6c23f0c8da73e3e92'),
    'ft-false': (INNER+'.H1',47502636064,15929702000,'24fa744c082d77eca656f31eee08c9f46a0f64705658d9e6d63c6d4b5a0e2d82'),
    'ft-true': (INNER+'.H2',47502636064,15929950585,'074fd63c23211a8abb1d5aaee165b87c43e6baa267a53da0a3e8ef6d23202ec9'),
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def hashes(data):
    return {line.split(maxsplit=1)[1].removeprefix('./'):line.split()[0]
            for line in data.decode().splitlines() if line.strip()}

def theorem(problem):
    base, leaf = problem.rsplit('.', 1)
    return 'OMA.R_'+base.replace('.','_')+'.'+leaf

def accepted(v, target, arity):
    assert v['ok'] and v['errors']==[] and v['verdict']=='accepted'
    assert v['reason']=='kernel accepted; axioms within propext, Classical.choice, Quot.sound'
    assert v['target']==theorem(target) and v['polarity']=='proof'
    assert len(v.get('hypotheses',[]))==arity
    audit=re.search(r'depends on axioms:\s*\[([^\]]+)\]',v['log'])
    assert audit and {a.strip() for a in audit[1].split(',')}=={'propext','Classical.choice','Quot.sound'}
    return [l for l in v['log'].splitlines() if 'warning:' in l]

def read_zip(data, expected):
    assert sha(data)==expected
    return zipfile.ZipFile(io.BytesIO(data))

def verify(bundle):
    assert __debug__, 'Run without python -O so evidence assertions are active.'
    inputs=json.loads(bundle.read('ancestors.json'))
    assert len(inputs)==7 and inputs[-1]['blob']=='3462c696acc98632d11eea31cf014a0d1b1068fb'
    raw=read_zip(bundle.read('reductions.zip'), RED_ARCHIVE[2])
    cmds=json.loads(raw.read('commands.json'))
    assert VERSION in raw.read('lean-version.txt').decode()
    assert FORMAL in raw.read('pins.txt').decode().splitlines()
    checked={}
    reductions={}
    for rid,member,arity,target in [(RED,'four-way',4,ROOT),(INNER,'reducer',2,RED+'.H2')]:
        rv=raw.read(member+'.verdict.json')
        v=json.loads(rv); warnings=accepted(v,target,arity)
        c=next(c for c in cmds if c.get('stdout')==member+'.stdout')
        assert c['exit']==0 and c['command'][:3]==['bash','tools/check.sh',v['file']]
        source=bundle.read('outer.lean') if rid==RED else raw.read('reduction.lean')
        assert sha(source)==ORIGINAL_REDUCTIONS[rid]
        if rid==RED:
            assert blob(source)=='a8a3d80f99be43e135a7171d9def6f1cf153b8a9'
        assert v['theorem']=='OMA.R_'+rid.replace('.','_')+'.main'
        assert v['file']=='reductions/'+rid+'.lean'
        assert blob(bundle.read('executed.yml'))=='6be42e69213fdf4a62fe8ee7abd9090402427703'
        assert blob(bundle.read('driver.py'))=='1f426a4fb6759e3b366964e0446f31388f4bc7c2'
        reductions[rid]=source
        checked[rid]=dict(type='reduction',target=v['target'],premises=[theorem(rid+'.H'+str(i+1))
            for i in range(arity)],run=RED_ARCHIVE[0],artifact=RED_ARCHIVE[1],command=c['command'],
            source_sha256=sha(source),verdict_sha256=sha(rv),warnings=warnings)
    leaves={}
    for case,(problem,run,aid,digest) in LEAVES.items():
        z=read_zip(bundle.read(case+'.zip'),digest)
        contents=hashes(z.read('SHA256SUMS'))
        assert set(z.namelist())==set(contents)|{'SHA256SUMS'}
        assert all(sha(z.read(f))==v for f,v in contents.items())
        rv=z.read('verdict.json');v=json.loads(rv); warnings=accepted(v,problem,0)
        assert v['theorem']=='OMA.solution' and v['file']=='proofs/'+problem+'.lean'
        assert z.read('checker.exit').strip()==b'0' and z.read('lint.exit').strip()==b'0'
        revisions=z.read('revisions.txt').decode().splitlines()
        assert revisions[1:3]==[FORMAL,MATHLIB] and VERSION in z.read('lean-version.txt').decode()
        assert str(run) in z.read('run-url.txt').decode()
        source=z.read('submission.lean')
        assert z.read('source.blob').decode().strip()==blob(source)
        assert list(hashes(z.read('proof.sha256')).values())==[sha(source)]
        canonical=hashes(z.read('canonical-inputs.sha256'))
        assert canonical['tools/check.sh']==STOCK
        ancestor={line.split()[3]:line.split()[2] for line in z.read('ancestor-blobs.txt').decode().splitlines()}
        assert ancestor=={r['path']:r['blob'] for r in inputs}
        assert all(canonical[r['path']]==r['sha256'] for r in inputs)
        parents={RED,INNER} if problem.startswith(INNER+'.') else {RED}
        assert {f for f in z.namelist() if f.startswith('prerequisites/')}=={'prerequisites/'+p+'.lean' for p in parents}
        for p in parents:
            assert z.read('prerequisites/'+p+'.lean')==reductions[p]
            assert canonical['reductions/'+p+'.lean']==sha(reductions[p])
        checked[problem]=dict(type='leaf',target=v['target'],premises=[],case=case,run=run,artifact=aid,
            command=z.read('command.txt').decode().strip(),revisions=revisions,source_sha256=sha(source),
            verdict_sha256=sha(rv),warnings=warnings)
        leaves[case]=v['target']
    assert checked[RED]['premises']==[leaves['ff'],checked[INNER]['target'],leaves['tf'],leaves['tt']]
    assert checked[INNER]['premises']==[leaves['ft-false'],leaves['ft-true']]
    return dict(problem=ROOT, target=theorem(ROOT), stock_verdicts=7, undischarged_case_premises=[],
        lean_commit=VERSION,formal_commit=FORMAL,mathlib_commit=MATHLIB,checked=checked,ancestors=inputs,
        archive_hashes={**{'reductions.zip':RED_ARCHIVE[2]},**{k+'.zip':v[3] for k,v in LEAVES.items()}},
        scope='The seven stock verdicts close the specified finite case. The archived originals contain style warnings; the separately scheduled normalized-source run and single-theorem build are distinct checks.')

def write_bundle(out):
    root=Path(__file__).resolve().parent
    red=root.parent/'w138-bridge-audit/hosted/47502562821'
    inputs=json.loads((root/'whole/manifest.json').read_text())['inputs'][:7]
    files={'reductions.zip':(red/'artifact.zip').read_bytes(),'ancestors.json':json.dumps(inputs,indent=2).encode(),
           'driver.py':(red/'driver.py').read_bytes(),'executed.yml':(red/'executed.yml').read_bytes(),
           'outer.lean':(root/'official-current/original-ff/logs/prerequisites'/(RED+'.lean')).read_bytes()}
    files.update({k+'.zip':(root/'official-current'/('original-'+k)/'checker.zip').read_bytes() for k in LEAVES})
    with zipfile.ZipFile(out,'w') as z:
        for k,data in sorted(files.items()):
            header=zipfile.ZipInfo(k);header.compress_type=zipfile.ZIP_DEFLATED;z.writestr(header,data)

if __name__=='__main__':
    cli=argparse.ArgumentParser(__doc__)
    cli.add_argument('archive',type=Path);cli.add_argument('--assemble',action='store_true');args=cli.parse_args()
    if args.assemble:write_bundle(args.archive)
    with zipfile.ZipFile(args.archive) as bundle:
        print(json.dumps(verify(bundle),indent=2))
