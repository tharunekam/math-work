"""Transcribe a validated, mixed-sign original AP hitting certificate into small ordinary Lean modules."""
from pathlib import Path
import gzip,hashlib,json,re,subprocess,sys,tempfile
here=Path(__file__).resolve().parent;record=Path(sys.argv[1]);binary=Path(sys.argv[2]);out=Path(sys.argv[3]).resolve();out.mkdir(exist_ok=True,parents=True)
r=json.loads(record.read_bytes());i=r['canonical_id'];assert r['source_checked'] and r['source_roster_git']=='858730a9e0d947ca88c10b054d97980925d7640e'
sha=lambda b:hashlib.sha256(b).hexdigest();b=gzip.decompress(binary.read_bytes());assert sha(b)==r['original_ordinal_sha256'] and sha(binary.read_bytes())==r['compressed_sha256']
component=r.get('component','')
assert component=='' or re.fullmatch(r'Choice[1-9][0-9]*',component)
prefix='CanonicalCase'+str(i)+component;ns='GreenHitting.'+prefix
with tempfile.TemporaryDirectory()as loc:
 q=Path(loc);(q/'original.u16').write_bytes(b);d=q/'split'
 subprocess.run([sys.executable,str(here/'emit_signed.py'),str(q/'original.u16'),str(d),'--expected-sha',sha(b),'--guard',str(record.resolve()),'--shards','1','--limit','180'],check=True,stdout=subprocess.DEVNULL)
 result=json.loads((d/'partition.json').read_bytes());assert result['original_positive_edges']==2279 and result['true_AP_words']==r['original_proof']['nodes'] and result['zero_based_reds']==[v-1 for v in r['guard']if v>0] and result['zero_based_blues']==[-v-1 for v in r['guard']if v<0]
 def adapted(x):
  return x.replace('GreenHitting.F6Prefix18',ns)
 def emit(n,src):
  (out/(n+'.lean')).write_text(adapted(src));mods.append(n)
 mods=[];s=(d/'APStates.lean').read_text();body=s[s.index('namespace GreenHitting.F6Prefix18'):s.index('end GreenHitting.F6Prefix18')]
 states=body[body.index('def s0 : '):].strip().splitlines();imported=[]
 for start in range(0,len(states),384):
  n=prefix+'States'+str(start//384).zfill(3);emit(n,'import PureCut\nnamespace '+ns+'\n'+'\n'.join(states[start:start+384])+'\nend '+ns+'\n');imported.append(n)
 n=prefix+'States';emit(n,''.join('import '+m+'\n'for m in imported))
 s=(d/'APShard00.lean').read_text();look=s[:s.index('end GreenHitting.F6Prefix18')]
 chunks=re.findall(r'^(theorem step\d+ .*?)(?=^theorem step\d+ |\Z)',look,re.M|re.S)
 assert len(chunks)==result['chunk_count'];imported=[]
 header='namespace '+ns+'\nset_option maxHeartbeats 160000000\nset_option maxRecDepth 200000\n'
 for start in range(0,len(chunks),12):
  n=prefix+'Cuts'+str(start//12).zfill(3)
  emit(n,'import '+prefix+'States\n'+header+''.join(chunks[start:start+12])+'\nend '+ns+'\n');imported.append(n)
 s=(d/'APJoined.lean').read_text();at=s.index('theorem p0 ');end=s.index('def seed : ');joins=s[at:end].strip().splitlines();assert len(joins)==len(chunks)
 imports=''.join('import '+m+'\n'for m in imported)
 for start in range(0,len(joins),270):
  n=prefix+'Join'+str(start//270).zfill(3);emit(n,imports+header+'\n'.join(joins[start:start+270])+'\nend '+ns+'\n');imports='import '+n+'\n'
 n=prefix+'Numerical';emit(n,'import SignedOfCut\n'+imports+header+s[end:])
 binder_template=(here/'Canonical.lean.in').read_text()
 if component:
  before,marker,_=binder_template.partition('private theorem transfer');assert marker
  binder_template=before+'end GreenHitting.CanonicalCaseCASEID\n#print axioms GreenHitting.CanonicalCaseCASEID.signedOriginal\n'
 binder=binder_template.replace('CanonicalCaseCASEID',prefix).replace('CASEID',str(i)).replace('GUARD','['+','.join('('+str(abs(v)-1)+','+('true'if v>0 else'false')+')'for v in r['guard'])+']')
 n=prefix+'Original';emit(n,'import '+prefix+'Numerical\nimport OriginalBridge\nimport HistoricalCover\nnamespace '+ns+'\n'+binder)
 result['canonical_id']=i;result['modules']=mods;result['source_sha256']={m:sha((out/(m+'.lean')).read_bytes())for m in mods}
 (out/(prefix+'-sources.json')).write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(dict(id=i,original_words=result['true_AP_words'],cut_count=result['chunk_count'],modules=len(mods))))
