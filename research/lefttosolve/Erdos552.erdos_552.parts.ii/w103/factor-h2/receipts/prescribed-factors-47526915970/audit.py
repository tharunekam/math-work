"""Verify the original prescribed-factors Actions archive against its Git source tree."""
from hashlib import sha256
from pathlib import Path
import json,re,subprocess,sys,zipfile
here=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve()
commit='6f323897902e87a6ab223cec7970fb4ce0a548d1'
base='research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/'
p=base+'official/proofs/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H1.lean'
v=base+'factor-h2/prescribed/verify.py'
t=base+'factor-h2/prescribed/BoundedFactors.lean'
wf='.github/workflows/w103-prescribed-factors.yml'
def git(*args):return subprocess.check_output(['git','-C',str(repo),*args])
def read(path):return git('show',commit+':'+path)
def oid(path):return git('rev-parse',commit+':'+path).decode().strip()
H=lambda b:sha256(b).hexdigest()
raw=(here/'original.zip').read_bytes()
assert len(raw)==2578 and H(raw)=='934f6866a76499969943536105daa116ed60da16858775dbeab8e9329f2e303f'
source=read(p)
first=b'import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1\n'
last=b'theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H1 := Ramsey552.GraphRegular.scheduled\n'
assert source.startswith(first) and source.endswith(last)
engine=source[len(first):-len(last)]
assert engine.startswith(b'import Mathlib\n') and b'OMA.' not in engine and b'OMAReductions' not in engine
names=['Ramsey552.BoundedFactors.'+x for x in ['prescribed','eventual_prescribed','near_minimum']]
target=read(t)
assert not re.search(rb'\b(?:axiom|sorry|admit)\b',engine+target)
probe=('import BoundedFactors\n'+''.join('#print axioms '+n+'\n' for n in names)).encode()
wf_data=read(wf);verify=read(v)
assert b'ref: 0df444a360eaa60ab8c11dca51a86af692955474' in wf_data and b'leanprover/lean4:v4.33.1' in wf_data
assert b'original[len(first):-len(last)]' in verify and b'args = [exe,"-j1"]' in verify
with zipfile.ZipFile(here/'original.zip') as z:
 members={n:z.read(n) for n in z.namelist()}
 assert set(members)=={n+'.log' for n in ('FactorEngine','BoundedFactors','Reimport')}|{'source-commit.txt','mathlib-commit.txt','lean-version.txt','verification.json'}
 report=json.loads(members['verification.json'])
 assert members['source-commit.txt'].decode().strip()==commit
 assert members['mathlib-commit.txt'].decode().strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
 version=members['lean-version.txt'].decode().strip()
 assert 'version 4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
 assert report['registered_source_sha256']==H(source)=='85cdd9c1be8d9f0d3ae6a8d46707b74de9517d3de35362007d2fee42abdf5a07'
 assert [r['module'] for r in report['modules']]==['FactorEngine','BoundedFactors','Reimport']
 for r,data in zip(report['modules'],[engine,target,probe],strict=True):
  n=r['module']; log=members[n+'.log'].decode()
  assert r['source_sha256']==H(data) and not re.search(r'\bsorryAx\b|: error:|declaration uses .sorry',log)
  assert r['passed'] and r['exit']==0 and r['argv']==['lean','-j1',*(['-o',n+'.olean'] if n!='Reimport' else []),n+'.lean']
  decls={t:sorted(s.strip() for s in axs.split(',')) for t,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
  assert len(decls)==(0 if n=='FactorEngine' else 3)
  assert set(decls)==(set() if n=='FactorEngine' else set(names)) and decls==r['axiom_reports']
  assert all(set(a)=={'propext','Classical.choice','Quot.sound'} for a in decls.values())
  assert r['style_warnings']==log.count('warning:')==(17 if n=='FactorEngine' else 0)
 summary={'verdict':'accepted','run':47526915970,'artifact':15939469618,'sha256':H(raw),'archive_bytes':len(raw),
  'source_commit':commit,'mathlib':members['mathlib-commit.txt'].decode().strip(),'compiler':version,
  'sha256_archive_members':{n:H(b) for n,b in members.items()},
  'source_objects':{f:{'git_blob':oid(f),'sha256':H(content)} for f,content in [(p,source),(t,target),(wf,wf_data),(v,verify)]},
  'modules':report['modules'],'scope':'General graph-factor theorems. Engine is the registered H1 proof with precisely its OMA import and terminal declaration removed.'}
 print(json.dumps(summary,indent=2))
