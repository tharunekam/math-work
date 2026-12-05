"""Reconstruct the 50-module dependency closure, and seal it beside the original Actions receipt."""
from hashlib import sha256
from pathlib import Path
import gzip,io,json,re,subprocess,tarfile,tempfile,zipfile
p=Path(__file__).resolve().parent
root=p.parents[4]
previous=root/'new-run/turan/diagnostics/47514998350'
repaired=p.parents[1]/'dual-repair'
H=lambda b:sha256(b).hexdigest()
raw=(p/'authenticated.zip').read_bytes();digest=H(raw)
assert digest=='3f1e02de8a8634c107fb11a2d9be82e8bdd16062e4f4ef2f7c3015ec3bdb23af'
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==67
 files={n:z.read(n) for n in z.namelist()}
v=json.loads(files['regular-turan-verdict.json']);rows={j['module']:j for j in json.loads(files['modules.json'])}
assert v['target']=='Ramsey552.RegularTuran.ratio_tends_to_one' and v['verdict']=='accepted'
assert v['mathlib_commit']==files['mathlib-commit.txt'].decode().strip()=='e465da23299d8d4561ea6d0f4d56728c46ece88f'
assert v['source_commit']==files['source-commit.txt'].decode().strip()=='778720c6496f2b12cdeb23b0c133cc8f7f3a2e10'
compiler=files['lean-version.txt'].decode().strip()
assert 'version 4.37.0-rc2' in compiler and '97c12b4b3a30da846df0acb6ea9bedffa21428ea' in compiler
assert set(v['axioms'])=={'propext','Classical.choice','Quot.sound'}
assert v['reimport']['exit']==0
assert H(files['RegularTuranReimport.lean'])==v['reimport']['source_sha256']
assert H(files['RegularTuranReimport.log'])==v['reimport']['log_sha256']
assert b'Filter.Tendsto' in files['RegularTuranReimport.log'] and b'sorryAx' not in files['RegularTuranReimport.log']
assert b'warning:' not in files['RegularTuran.log']+files['RelativePrimes.log']
assert {n for n,r in rows.items() if not r['passed']}=={'RamseyThreshold','RamseyDensity'}
sources={};prepared={};declarations=set()
bundle=previous/'regular-turan-proof.tar.gz'
assert H(bundle.read_bytes())=='af0479467c1e98a0d005b847fab816337673765bc1a092254d73508ad5579942'
with tarfile.open(bundle) as tar:
 old=json.load(tar.extractfile('verdict.json'))
 for n,prior in old['dependencies'].items():
  src=(repaired/(n+'.lean')).read_bytes() if n in {'RegularTuran','RelativePrimes'} else tar.extractfile('sources/'+n+'.lean').read()
  r=rows[n];new=v['closure'][n];log=files[n+'.log']
  assert H(src)==r['sha256']==new['source_sha256'] and H(log)==new['log_sha256']
  assert new['object_sha256'] and len(new['object_sha256'])==64
  assert r['passed'] and r['exit_code']==0 and not r['unexpected_axioms']
  assert not re.search(rb'sorryAx|: error:|declaration uses .sorry',log)
  matches=re.findall(rb"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
  for sym,ax in matches:
   assert not ax or set(ax.decode().split(', '))<=set(v['axioms'])
   declarations.add(sym.decode())
  local=new['imports']
  assert set(local)==set(prior['local_imports'])<=set(sources)
  sources[n]=src;prepared[n]={**new,'local_imports':local,'exit':0}
assert len(sources)==len(v['closure'])==50
assert set(prepared)==set(v['closure']) and v['target'] in declarations
assert not {'RamseyThreshold','RamseyDensity'}&set(prepared)
summary={'verdict':'accepted','target':v['target'],'proof_source_commit':v['source_commit'],'mathlib_commit':v['mathlib_commit'],
 'compiler':compiler,'artifact_id':15938550192,'job':145684257679,'run':47523329550,'archive_sha256':digest,
 'dependencies':prepared,'reported_axioms':v['axioms'],'reimport':v['reimport'],'distinct_declarations':sorted(declarations),
 'warnings_in_ratio_source':0,'warnings_in_prime_adapter':0,'all_67_archive_member_hashes':{n:H(d) for n,d in sorted(files.items())},
 'aggregate_failures_outside_the_closure':['RamseyThreshold','RamseyDensity']}
(p/'independent-verdict.json').write_text(json.dumps(summary,indent=2)+'\n')
for n in ['RegularTuranReimport.log','RegularTuranReimport.lean','regular-turan-verdict.json','RegularTuran.log','RelativePrimes.log','RamseyThreshold.log','RamseyDensity.log']:(p/n).write_bytes(files[n])
package={'reproduce.py':(previous/'reproduce.py').read_bytes(),'verdict.json':(p/'independent-verdict.json').read_bytes(),
 'actions.zip':raw,**{'sources/'+m+'.lean':src for m,src in sources.items()}}
out=p/'regular-turan-clean-proof.tar.gz'
with out.open('wb') as disk,gzip.GzipFile(filename='',mode='wb',fileobj=disk,mtime=0) as gz,tarfile.open(fileobj=gz,mode='w') as tar:
 for name,data in package.items():
  f=tarfile.TarInfo(name);f.size=len(data);f.mode=0o644;f.mtime=0;tar.addfile(f,io.BytesIO(data))
with tempfile.TemporaryDirectory(dir=p) as tmp,tarfile.open(out) as tar:
 tar.extractall(tmp,filter='data')
 subprocess.run(['python3','-I',str(Path(tmp)/'reproduce.py')],check=True)
print('Verified',len(files),'members,',len(prepared),'source modules,',len(declarations),'declarations, export',out.stat().st_size,H(out.read_bytes()))
