"""Audit the original Actions archive against the checked Git commit and kernel logs."""
from pathlib import Path
from hashlib import sha1,sha256
import json,re,subprocess,sys,zipfile
here=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve()
archive=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else here/'original.zip'
head='5993052c90c9e23e7cb1d4b8d007fbee86f2a928'
mathlib='0df444a360eaa60ab8c11dca51a86af692955474'
h1='Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H1.lean'
base='research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/'
paths={h1:base+'official/proofs/'+h1,'BoundedFactors.lean':base+'factor-h2/prescribed/BoundedFactors.lean',**{n:base+'factor-h2/packing/'+n for n in ['FactorPacking.lean','PackingBudget.lean','verify_hosted.py']},'workflow.yml':'.github/workflows/w103-factor-packing.yml'}
H=lambda x:sha256(x).hexdigest()
G=lambda x:sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()
def git(path):return subprocess.check_output(['git','-C',str(repo),'show',head+':'+path])
source={n:git(p) for n,p in paths.items()}
raw=archive.read_bytes()
assert H(raw)=='ead19564b675c4a5d733c91958cc68cffbdef890852855603928ffa539d7a81e' and len(raw)==106240
with zipfile.ZipFile(archive) as z:
 names=[n for n in z.namelist() if not n.endswith('/')]
 assert len(names)==len(set(names))
 files={n:z.read(n) for n in names}
checksums={row.split('  ',1)[1].removeprefix('./'):row.split('  ',1)[0] for row in files['SHA256SUMS'].decode().splitlines()}
assert set(checksums)==set(files)-{'SHA256SUMS'}
assert all(H(files[n])==h for n,h in checksums.items())
assert files['source-commit.txt'].decode().strip()==head and files['mathlib-commit.txt'].decode().strip()==mathlib
manifest=files['mathlib-manifest.json']
assert H(manifest)=='1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03' and G(manifest)=='1a4cd1dbe61cb8ca3779d972a6ffcd415ce50c52'
packages={p['name']:p['rev'] for p in json.loads(manifest)['packages']}
assert len(packages)==8 and all(re.fullmatch('[0-9a-f]{40}',v) for v in packages.values())
version=files['lean-version.txt'].decode().strip()
assert 'version 4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
assert b'ref: '+mathlib.encode() in source['workflow.yml'] and b'leanprover/lean4:v4.33.1' in source['workflow.yml']
first=b'import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1\n'
last=b'theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H1 := Ramsey552.GraphRegular.scheduled\n'
assert source[h1].startswith(first) and source[h1].endswith(last)
engine=source[h1][len(first):-len(last)]
assert engine.startswith(b'import Mathlib\n') and b'OMA.' not in engine
for n in (h1,'FactorPacking.lean','PackingBudget.lean','BoundedFactors.lean'):assert files['sources/'+n]==source[n]
assert files['sources/FactorEngine.lean']==engine
target={'FactorEngine':[],'BoundedFactors':['prescribed','eventual_prescribed','near_minimum'],'PackingBudget':['iff_capacity','step','maximal'],'FactorPacking':['packing','count']}
targets={m:['Ramsey552.'+m+'.'+n for n in ns] for m,ns in target.items()}
fresh=[n for ns in targets.values() for n in ns]
targets['Reimport']=fresh
assert len(fresh)==8
probe=('import FactorPacking\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in fresh)).encode()
assert files['sources/Reimport.lean']==probe
ver=json.loads(files['verification.json'])
assert ver['verdict']=='accepted' and ver['source_commit']==head and ver['mathlib']==mathlib
assert ver['h1_sha256']==H(source[h1])=='85cdd9c1be8d9f0d3ae6a8d46707b74de9517d3de35362007d2fee42abdf5a07'
assert ver['prescribed_dependency_run']==47526915970 and ver['prescribed_dependency_artifact_sha256']=='934f6866a76499969943536105daa116ed60da16858775dbeab8e9329f2e303f'
assert list(ver['modules'])==list(targets)
results={}
for m,ns in targets.items():
 r=ver['modules'][m]; b=files[m+'.log']; out=b.decode(); src=files['sources/'+m+'.lean']
 assert H(b)==r['stdout_sha256'] and H(src)==ver['source_sha256'][m]
 assert not re.search(rb'\b(?:axiom|sorry|admit)\b',src)
 assert not re.search(r'\bsorryAx\b|: error(?:\(|:)|declaration uses .sorry',out)
 assert r['argv']==['lean','-j1',*(['-o',m+'.olean'] if m!='Reimport' else []),m+'.lean']
 assert r['exit']==0 and r['passed'] and (m=='Reimport' or r['object_bytes']>0)
 assert out.count('warning:')==r['style_warnings']
 ax={n:sorted([a.strip() for a in v.split(',') if a.strip()]) for n,v in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out)}
 assert ax==r['axioms'] and set(ns)<=set(ax)
 assert all(set(ax[n])<={'propext','Classical.choice','Quot.sound'} for n in ax)
 if m=='Reimport':
  assert set(ns)==set(ax) and all(re.search(r'^'+re.escape(n)+r'\b',out,re.M) for n in ns)
 results[m]={**r,'expected_declarations':ns}
out={'verdict':'accepted','run':47537759279,'job':145728906037,'artifact':15942792425,'immutable_source_commit':head,'mathlib':mathlib,'mathlib_manifest_sha256':H(manifest),'mathlib_manifest_git_blob':G(manifest),'pinned_package_commits':packages,'compiler':version,'original_archive_sha256':H(raw),'original_archive_bytes':len(raw),'original_archive_git_blob':G(raw),'hashes_every_member':{n:H(v) for n,v in files.items()},'source_git_blobs':{paths[n]:G(v) for n,v in source.items()},'compile_and_fresh_import':results,'scope':'Two spanning perfect matching packing theorems, three budget lemmas, and three recompiled prescribed-factor results. The original registered H1 source is embedded and used with just its OMA import and terminal declaration removed. General H2 remains outside this check.'}
print(json.dumps(out,indent=2))
