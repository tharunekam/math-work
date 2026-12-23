"""Run every remaining exact extraction against the prebuilt original native module."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
out=Path('/tmp/stock-w631-ground')
source=Path('local-packets/numeral-safe/native-ground')
binary='./lean-4.33.1-linux/bin/lean'
env=dict(os.environ,LEAN_PATH=str(out))
plan=json.loads((source/'plan.json').read_text())
records=[]
for row in sorted(plan,key=lambda r:(r['category']=='passPart',r['file'])):
    path=source/row['file']
    prefix=out/('numeric-'+path.stem)
    f=prefix.with_suffix('.json')
    if not f.exists() or not f.read_text():
        result=subprocess.run([sys.executable,'measured-lean.py',str(prefix),binary,'-j1','-M600',str(path)],env=env)
        if result.returncode:
            print('native failure:',path,result.returncode,flush=True)
            raise SystemExit(result.returncode)
    verdict=json.loads(f.read_text())
    stdout=prefix.with_suffix('.stdout').read_bytes()
    stderr=prefix.with_suffix('.stderr').read_bytes()
    expected=["'NumericalReceipt."+n+"' depends on axioms: [propext]" for n in row['assertions']]
    assert verdict['exit']==0 and not stderr and stdout.decode().splitlines()==expected,(path,verdict,stdout,stderr)
    records.append({**row,'command':verdict['command'],'exit':verdict['exit'],'maxRSSKiB':verdict['maxRSSKiB'],
        'seconds':verdict['wall'],'sourceSHA256':hashlib.sha256(path.read_bytes()).hexdigest(),
        'stdoutSHA256':hashlib.sha256(stdout).hexdigest()})
    print('ground',len(records),'of',len(plan),'passed',row['file'],flush=True)
    (out/'all-345-live.json').write_text(json.dumps(records,indent=2)+'\n')
assert sum(len(r['assertions']) for r in records)==345 and len(records)==43
(out/'all-345-complete.json').write_text(json.dumps({'candidateGitBlob':'57ec64549092a7f45ca561e0f061eb84990d7d0f','definitionSourceSHA256':hashlib.sha256((source/'KeyedNumerical.lean').read_bytes()).hexdigest(),'compiledOleanSHA256':hashlib.sha256((out/'KeyedNumerical.olean').read_bytes()).hexdigest(),'auditedDeclarations':345,'rows':records},indent=2)+'\n')
