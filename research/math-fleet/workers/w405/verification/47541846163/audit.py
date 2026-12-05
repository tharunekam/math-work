from pathlib import Path
from hashlib import sha1,sha256
import json,re,subprocess,zipfile
root=Path(__file__).resolve().parents[4];dest=Path(__file__).resolve().parent
sha=lambda b:sha256(b).hexdigest()
oid=lambda b:sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
git=lambda p,*a:subprocess.check_output(['git','-C',str(p),*a]).decode().strip()
raw=(dest/'original.zip').read_bytes()
assert len(raw)==12919 and sha(raw)=='cbc7744de2c871886648b4f986f7c694a0268d66ad89336af5ab6eca6b1c6813'
with zipfile.ZipFile(dest/'original.zip') as z: files={n:z.read(n) for n in z.namelist() if not n.endswith('/')}
sums={p.removeprefix('./'):h for h,p in (s.split('  ',1) for s in files['SHA256SUMS'].decode().splitlines())}
assert set(sums)==set(files)-{'SHA256SUMS'} and all(sha(files[p])==h for p,h in sums.items())
I=json.loads(files['inputs.json']);L=json.loads(files['lint.json']);v=json.loads(files['verdict.json'])
target='Erdos64.erdos_64.R1.H1.R1.H2.R3.H1';file='proofs/'+target+'.lean';head='62e31a5b78c58c14c9dad51bdbb68cf8b7f1ee4a'
assert I['worker']==head and I['canonical']=='cecfaa30a3a051bed13c56bb1654a58f893f4778' and I['formal']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
source=files['sources/Solution.lean'];assert sha(source)==I['request']['sources']['Solution']=='426013067f282c333890a4007a806d0d79d3dd59663ea59e719d93a74fef448d'
assert oid(source)==git(root/'work','rev-parse',head+':research/math-fleet/workers/w405/lean/Solution.lean')=='7fe1e9555768f58938fd445e832cbad1df696502'
for n,s in I['ancestry'].items():assert git(root/'upstream','rev-parse',I['canonical']+':'+n)==s
assert len(I['ancestry'])==3 and L['ok'] and not L['errors'] and L['file']==file and L['target']=='OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R3.H1'
assert v['verdict']=='rejected' and v['reason']=='does not compile' and v['prerequisite'] in I['ancestry']
assert files['checker.exit'].strip()==b'1' and files['job-state.txt'].strip()==b'failure'
assert files['command.txt'].decode().strip()=='bash /repo/tools/check.sh '+file+' /out/verdict.json'
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in files['lean-version.txt'].decode()
pins=dict(line.split('\t') for line in files['package-pins.tsv'].decode().splitlines())
assert pins=={p['name']:p['rev'] for p in json.loads(git(root/'checker-runtime/formal','show',I['formal']+':lake-manifest.json'))['packages']}
assert len(pins)==9 and pins['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
assert v['log'].count('maximum number of heartbeats (200000)')==2 and "unknown constant 'W405.extraction'" in v['log']
assert 'OMA.solution, Quot.sound' in v['log']
for p in ['verdict.json','checker.log','checker.exit','inputs.json','SHA256SUMS','command.txt','lean-version.txt','package-pins.tsv']:(dest/p).write_bytes(files[p])
out={'verdict':'rejected','reason':v['reason'],'run':47541846163,'job':145741636902,'artifact':15946519070,'source_commit':head,'source_sha256':sha(source),'source_git_blob':oid(source),'archive_sha256':sha(raw),'archive_git_blob':oid(raw),'archive_bytes':len(raw),'canonical':I['canonical'],'formal':I['formal'],'canonical_prerequisites':I['ancestry'],'package_pins':pins,'target':L['target'],'member_sha256':{n:sha(b) for n,b in files.items()},'diagnosis':'The single 200,000-heartbeat extraction declaration timed out in definitional reduction applying the already checked completion lemma. The concluding missing constant and self-reference do not establish OMA.solution.'}
(dest/'independent-audit.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['archive_git_blob'],len(files))
