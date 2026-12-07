from pathlib import Path
from functools import lru_cache
import hashlib,os,sys,json,re,subprocess,time,shutil
root=Path.cwd();old=root.parent/'w91-pair-variation-clean';oldtree=old/'lean-replay';build=root/'lean-replay';build.mkdir(exist_ok=True);receipt=root/'receipt';receipt.mkdir(exist_ok=True)
src=Path(sys.argv[1]).resolve()
roots=['WilsonZeroCouplingCovariance','WilsonPairFunctionals','WilsonLatticeReflection','WilsonHalfIndex','WilsonHalfGeometry','WilsonSiteGluing','WilsonPeriodicReflection']
canonical=(root/'canonical.lean').read_bytes();assert hashlib.sha1(b'blob '+str(len(canonical)).encode()+b'\0'+canonical).hexdigest()=='e09f8f87ac691242657e428415b95ca93cdd358d'
name='S_wpc_yang_mills_existence_and_mass_gap';t=canonical.decode();start=t.index('\ntheorem main :');end=t.index('\nend OMA.S_wpc_yang_mills_existence_and_mass_gap',start);defs=t[:start]+'\n'+t[end:];assert (oldtree/'OMAStatements'/(name+'.lean')).read_text()==defs
shutil.copytree(oldtree/'OMAStatements',build/'OMAStatements',dirs_exist_ok=True)
records={};status={}
oldrec=json.loads((old/'receipt/modules.json').read_text())
@lru_cache(None)
def digest(folder,stem):
 p=folder/(stem+'.lean');s=p.read_bytes()
 imports=[i for clause in re.findall(r'^import\s+([^\n]+)',s.decode(),re.M) for i in clause.split() if (folder/(i+'.lean')).is_file()]
 return hashlib.sha256(s+b'\0'+b''.join(digest(folder,i)[0].encode() for i in imports)).hexdigest(),imports
def compile_one(stem):
 if stem in status:return status[stem]
 p=src/(stem+'.lean')
 if not p.exists():records[stem]={'state':'not_at_snapshot'};status[stem]=False;return False
 h,deps=digest(src,stem)
 if not all([compile_one(x) for x in deps]):status[stem]=False;records[stem]={'state':'blocked_by_dependency','deps':deps};return False
 shutil.copy(p,build/p.name)
 rec={'source':p.name,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'closure':h,'deps':deps}
 if (oldtree/(stem+'.olean')).exists() and (oldrec.get(stem,{}).get('exit')==0 or bool(oldrec.get(stem,{}).get('reused_from'))) and digest(oldtree,stem)[0]==h:
  shutil.copy(oldtree/(stem+'.olean'),build/(stem+'.olean'));rec['reused_from']='055c3ecdf757ec9f448e6a01deb12d2d84341b6c';ok=True
 else:
  cmd=['lean','-j1','-o',stem+'.olean',p.name];started=time.monotonic()
  with (receipt/(stem+'.log')).open('w') as f:r=subprocess.run(cmd,cwd=build,stdout=f,stderr=subprocess.STDOUT)
  ok=r.returncode==0;rec.update(command=cmd,exit=r.returncode,seconds=round(time.monotonic()-started,2))
 if ok and stem in roots:
  names=[];stack=[]
  for line in p.read_text().splitlines():
   if m:=re.match(r'^namespace ([\w.]+)',line):stack.append(m[1])
   elif re.match(r'^end(?: |$)',line) and stack:stack.pop()
   elif m:=re.match(r'^(?:theorem|lemma) ([\w]+)',line):names.append('.'.join(stack+[m[1]]))
  assert names
  aud=build/('Audit'+stem+'.lean');aud.write_text('import '+stem+'\n'+''.join('#print axioms '+n+'\n' for n in names))
  cmd=['lean','-j1',aud.name];log=receipt/('Audit'+stem+'.log')
  with log.open('w') as f:rr=subprocess.run(cmd,cwd=build,stdout=f,stderr=subprocess.STDOUT)
  a=log.read_text();ok=rr.returncode==0 and len(re.findall('depends on axioms:|does not depend on any axioms',a))==len(names)
  for match in re.findall(r'depends on axioms:\s*\[(.*?)\]',a,re.S):ok &= {v.strip() for v in match.split(',')}<={'propext','Quot.sound','Classical.choice'}
  if ok:shutil.copy(p,receipt/p.name);shutil.copy(aud,receipt/aud.name)
  rec.update(audit_exit=rr.returncode,audited=ok,names=names)
 status[stem]=ok;records[stem]=rec;print(stem,ok,'reused' if 'reused_from' in rec else 'compiled',flush=True);(receipt/'modules.json').write_text(json.dumps(records,indent=2)+'\n');return ok
for a in roots:compile_one(a)
(receipt/'summary.json').write_text(json.dumps({k:status[k] for k in roots},indent=2)+'\n')
