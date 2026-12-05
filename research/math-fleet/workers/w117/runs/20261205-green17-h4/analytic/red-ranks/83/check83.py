"""Compile real rank certificates and geometric Lean clauses using the catalogue's ordinary kernel."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,tarfile,time
work,res,code=map(Path,sys.argv[1:4]);os.chdir(work);res.mkdir(exist_ok=True);env={**os.environ,'LEAN_PATH':str(work)}
info=[];files={};fail=[];groups=[];base=code/'red-ranks'/'83'
def hx(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def generate(args):subprocess.run([sys.executable,'-I',*map(str,args)],cwd=work,check=True)
def group(name,order,bindings={}):
 ok=True
 for mod in order:
  s=Path(mod+'.lean');o=Path(mod+'.olean');log=res/(mod+'.log');tm=res/(mod+'.time')
  if mod in bindings:assert hx(s)==bindings[mod],mod
  cmd=['lean','-j1','-DElab.async=false','-o',str(o),str(s)]
  t=time.monotonic()
  with log.open('w') as out:q=subprocess.run(['/usr/bin/time','-f', '%M','-o',str(tm),*cmd],stdout=out,stderr=subprocess.STDOUT,env=env)
  data=log.read_text();bad=re.findall(r'^.*(?:warning:|error(?:\([^)]*\))?:|sorryAx|Lean.ofReduceBool).*$' ,data,re.M)
  objsha=hx(o) if q.returncode==0 else None
  info.append({'group':name,'module':mod,'command':cmd,'exit':q.returncode,'source':hx(s),'object':objsha,'elapsed':round(time.monotonic()-t,2),'peak_kib':int(tm.read_text().splitlines()[-1]),'issues':bad[:10],'axioms':[v for v in data.splitlines() if 'axioms' in v]})
  print(name,mod,q.returncode,bad[:1],info[-1]['elapsed'],flush=True);(res/'module-receipts.json').write_text(json.dumps(info,indent=2)+'\n')
  if q.returncode or bad:
   print(data[-2600:],flush=True);fail.append(name+':'+mod);ok=False;break
  files[mod]=[s,o]
 groups.append({'group':name,'success':ok});return ok
generate([code/'red-ranks'/'rank_certificate.py',84,5,work])
generate([base/'classify83.py',work])
a=json.loads(Path('Rank84-manifest.json').read_text());b=json.loads(Path('Rank83-manifest.json').read_text())
assert a['nodes']==618 and b['nodes']==1046
core=group('rank-logic',['RankRows','RankMatches'])
gap=group('gap',['Gap17']);base83=core and group('catalogue83',['Rank83Base'],b['sha256'])
center=gap and base83 and group('eight-83-patterns-at-interior',['Center83'])
if core:group('sharp84',a['order']+['True84','Sharp83'],a['sha256'])
i83=base83 and group('classifier83',b['order'][1:],b['sha256'])
root83=i83 and center and group('count83',['True83'])
rules=group('geometry-rules',['Edge83Rules'])
index=json.loads(Path('edge83-dualprimal.json').read_text());assert len(index)==12
success=[]
for row in index:
 n,j,offset=row['first_forbidden'],row['index'],row['offset']
 generate([base/'edge83_sources.py',n,j,offset,1,32,work,work])
 ident=f'S1O{offset}T{j}';manifest=json.loads(Path(f'edge83-{ident}-sources.json').read_text())
 assert manifest['steps']==row['checked']['retained_steps'] and manifest['input_sha256']==row['cnf_sha256']['sha256'] and manifest['lrat_sha256']==row['retained_positive_lrat']['sha256']
 if rules:success.append(group('geometry-'+ident,[x['name'] for x in manifest['modules']],{x['name']:x['sha256'] for x in manifest['modules']}))
w=next(r for r in index if r['first_forbidden']==230);mask=sum(1<<i for i in w['predecessor_reds'])
sample=(code/'red-ranks'/'Sharp83.lean').read_text().replace('Green17Sharp83','Green17Sharp229')
sample=re.sub(r'def red : Nat := \d+',f'def red : Nat := {mask}',sample)
sample=re.sub(r'def blue : Nat := \d+',f'def blue : Nat := {(1<<229)-1-mask}',sample)
sample=sample.replace('color 83','color 229').replace('red 2 (83/2)','red 2 (229/2)').replace('blue 16 (83/16)','blue 16 (229/16)').replace('blue 83=true','blue 229=true').replace('free red 83','free red 229').replace('blue 83 covers','blue 229 covers')
Path('Sharp229.lean').write_text(sample);group('concrete-sharp-229',['Sharp229'])
if len(success)==12 and all(success) and root83:group('all-83-in-230',['All83'])
(res/'group-status.json').write_text(json.dumps({'groups':groups,'failures':fail,'all_83_in_230':'All83' in files},indent=2)+'\n')
with tarfile.open(res/'actual-objects-and-sources.tar.xz','w:xz',preset=2) as tar:
 for pairs in files.values():
  for f in pairs:tar.add(f,arcname=f.name)
 for f in [Path('Rank84-manifest.json'),Path('Rank83-manifest.json'),*Path('.').glob('edge83-S*-sources.json')]:tar.add(f,arcname=f.name)
for m in ['Gap17','Rank84Close','True84','Sharp83','Rank83Close','True83','Sharp229','All83']:
 f=res/(m+'.log')
 if f.exists():print(f.read_text()[-1000:],flush=True)
if fail or 'All83' not in files:raise ValueError(fail)
