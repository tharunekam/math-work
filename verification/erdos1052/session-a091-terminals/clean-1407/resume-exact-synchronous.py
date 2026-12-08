import hashlib,json,os,shutil,subprocess,time
from datetime import datetime,timezone
from pathlib import Path
b=Path(__file__).resolve().parent
r=b/'canonical'; f=b/'formal'; d=b/'exact-receipts-synchronous'; d.mkdir(exist_ok=True)
t=b.parents[2]/'swarm-lean-4.33.1.Q2rKxH/lean-4.33.1-linux/bin'
expected='bf8d21fe6fa356d3982822270b8b6d7c16a82e07'
en=os.environ.copy()
en.update(PATH=str(t)+':'+en['PATH'],OMA_FC=str(f),OMA_CHECK_GIT_SOURCE='1',LEAN_NUM_THREADS='1',TMPDIR=str(b/'tmp'),MIMALLOC_PURGE_DELAY='0',MIMALLOC_EAGER_COMMIT='0',MIMALLOC_ARENA_EAGER_COMMIT='0',MALLOC_ARENA_MAX='1')
for key in ['LEAN_PATH','OMA_FC_TEMPLATE','OMA_FC_SHARED_SOURCES']:en.pop(key,None)
def git(*a):return subprocess.check_output(['git','-C',str(r),*a],text=True).strip()
def now():return datetime.now(timezone.utc).isoformat(timespec='seconds')
def command(cmd,tag,loc=d,working=r):
 start=now(); actual=git('rev-parse','HEAD')
 assert actual==expected
 with (loc/(tag+'.stdout')).open('wb') as out,(loc/(tag+'.stderr')).open('wb') as err: rc=subprocess.call(cmd,cwd=working,env=en,stdout=out,stderr=err)
 (loc/(tag+'-command.json')).write_text(json.dumps({'command':list(map(str,cmd)),'cwd':str(working),'git_commit':actual,'started_utc':start,'finished_utc':now(),'exit':rc},indent=2)+'\n')
 return rc
# Reuse the complete trusted native prefix, rooted in identical artifacts. Other
# sessions share this ancestry, while each stock replay stages private sources.
bindings=json.loads((b/'results/source-bindings.json').read_bytes())
inputs=[]
for path in sorted((r/'proofs').glob('*.lean')):
 prereqs=subprocess.check_output(['python3','-I','tools/proof_checkout.py','--prerequisites','proofs/'+path.name],cwd=r,text=True).splitlines()
 inputs.append(set(prereqs)&bindings['canonical_ancestors'].keys())
common=sorted(set.intersection(*inputs),key=len)
shared=Path('/home/agent/.codex/.arcade-git/aggregate-skills/full-check-sess-20261208-0555-bf1e/formal')
def product(x):return ('R_'+Path(x).stem.replace('.','_')+'.trace')
def harvest():
 with (b/'results/reused-prefix.log').open('a') as out:
  subprocess.run(['python3','-I',str(b/'reuse-completed.py')],cwd=b,stdout=out,check=True)
# The source-matched sibling prefix must exist and pass the canonical Lake trace check.
assert (b/'results/received-synchronous-prefix.json').is_file()
third='OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1'
assert not command(['lake','build','--no-build',third],'validate-transferred-third',d,f)
config=(f/'lakefile.toml'); canonical_lake=config.read_text()
line='name = "OMAReductions"'
assert canonical_lake.count(line)==1 and 'weakLeanArgs' not in canonical_lake
resource_config=canonical_lake.replace(line,line+'\nweakLeanArgs = ["-j1", "-DElab.async=false"]')
assert git('rev-parse','HEAD')==expected
subprocess.run(['python3','-I',str(b/'verify-inputs.py')],check=True,cwd=r)
for name in ('source-bindings.json','previous-environment-delta.json','reused-prefix.log'):
 if (b/'results'/name).exists():shutil.copy2(b/'results'/name,d/name)
assert not command(['lean','--version'],'lean-version')
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in (d/'lean-version.stdout').read_text()
bindings=json.loads((d/'source-bindings.json').read_bytes())
results=[]
for i,p in enumerate(sorted((r/'proofs').glob('*.lean')),1):
 target=p.stem; case='83' if i==1 else '11'; path='proofs/'+p.name; parent,step=target.rsplit('.',1); goal='OMA.R_'+parent.replace('.','_')+'.'+step
 loc=d/f'divisor-{case}'; loc.mkdir(exist_ok=True)
 assert not command(['python3','-I','tools/proof_checkout.py',path],'checkout',loc)
 assert not command(['python3','-I','tools/lint.py',path,'data/catalog.json'],'lint',loc)
 assert git('status','--porcelain')==''
 harvest()
 lint=json.loads((loc/'lint.stdout').read_bytes()); module=lint['imports']
 assert not command(['lean','--run',str(r/'tools/oma_stage.lean'),str(r),module,'--git'],'stage',loc,f)
 print(now(),'prebuilding exact ancestry for divisor',case,flush=True)
 config.write_text(resource_config)
 try:
  prebuild_status=command(['lake','build',module],'prebuild',loc,f)
 finally:
  config.write_text(canonical_lake)
 assert not prebuild_status
 assert not command(['lake','build','--no-build',module],'canonical-trace',loc,f)
 print(now(),'starting stock checker for divisor',case,flush=True)
 assert not command(['bash','tools/check.sh',path,str(loc/'verdict.json')],'stock',loc)
 verdict=json.loads((loc/'verdict.json').read_bytes())
 assert verdict.get('ok') is True and verdict['verdict']=='accepted' and verdict['target']==goal and verdict['theorem']=='OMA.solution'
 assert verdict['reason']=='kernel accepted; axioms within propext, Classical.choice, Quot.sound'
 assert not (loc/'stock.stdout').read_bytes()
 digest=hashlib.sha256(p.read_bytes()).hexdigest()
 assert digest==bindings['proofs'][p.name]
 row={'divisor':case,'file':path,'source_sha256':digest,'target':goal,'theorem':verdict['theorem'],'canonical_base':bindings['base'],'candidate':expected,'tree':bindings['tree'],'formal_conjectures':bindings['FC'],'mathlib':bindings['dependency_revisions']['mathlib'],'lean':(d/'lean-version.stdout').read_text().strip(),'exit':0,'verdict':verdict['verdict'],'axiom_audit':verdict['reason']}
 (loc/'receipt.json').write_text(json.dumps(row,indent=2)+'\n'); results.append(row);print(now(),case,verdict['verdict'],flush=True)
shutil.copy2(b/'results/reused-prefix.log',d/'reused-prefix.log')
assert len(results)==2
assert git('status','--porcelain')==''
(d/'summary.json').write_text(json.dumps({'session':'sess-20261208-1407-e5e9','complete':now(),'checks':results},indent=2)+'\n')
