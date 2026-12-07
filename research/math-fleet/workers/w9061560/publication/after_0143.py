"""Independently inspect the Green leaf in the 238 additional immutable all-title snapshots."""
from pathlib import Path
from datetime import datetime,timezone
import gzip,hashlib,json,re,subprocess
W=Path(__file__).resolve().parents[1];D=W.parent/'dec6-registry/next-leaf-reads/clearance-0155';dest=W/'clearance-0143';roster=json.loads((D/'clearance-roster.json').read_bytes());rows={(r['number'],r['headSha'])for r in roster['rows']};found={};bind={}
target='Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4';parts=target.split('.');direct={'proofs/'+'.'.join(parts[:k])+'.lean'for k in range(2,len(parts)+1)if k==2 or parts[k-1].startswith('H')}
def right(p):return p in direct or p.startswith(('proofs/'+target+'.','reductions/'+target+'.'))
def use(pr,h,method,e,names):
 k=pr,h
 if k in rows:bind[k]=(method,e);found[k]=[p for p in names if right(p)]
for l in (D/'clearance-all-paths.jsonl').read_text().splitlines():
 if not l.endswith('}'):continue
 j=json.loads(l)
 if j.get('exact') and j['tip']==j['source']:use(j['pr'],j['source'],'head_bound_full_patch',j['sha256'],j['filenames'])
for j in json.loads((D/'gh-recovery.json').read_bytes())['rows']:
 assert len(j['files'])==j['changed_files'];use(j['pr'],j['head'],'two_sided_rest_files',j['base'],[n for ns in j['files']for n in ns if n])
pat=re.compile(rb'(?:100644|100755|120000|40000) (Green14\.W_3_15\.[^\0]*)\0');cache={}
for l in (D/'original-sources.jsonl').read_text().splitlines():
 j=json.loads(l);key=(j['pr'],j['head']);
 if key in bind:continue
 names=[]
 for foo,oid in j['folders'].items():
  if foo not in ('proofs','reductions'):continue
  if oid not in cache:
   raw=subprocess.check_output(['git','--no-lazy-fetch','-C',str(D/'partial.git'),'cat-file','tree',oid]);assert hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==oid;cache[oid]=[m[1].decode()for m in pat.finditer(raw)]
  names.extend(foo+'/'+n for n in cache[oid]);
 use(*key,'original_tree_sha1',j['folders'],names)
assert set(bind)==rows,rows-set(bind)
o={'checked_at':datetime.now(timezone.utc).isoformat(),'range':['2026-12-07T01:43:00Z','2026-12-07T01:55:00Z'],'target':target,'versions':len(rows),'unresolved':[],'guarded_matches':[[*k,v]for k,v in found.items()if v],'bindings':[[*k,*v]for k,v in sorted(bind.items())]}
p=dest/'green-post-0155.json.gz';p.write_bytes(gzip.compress(json.dumps(o,separators=(',',':')).encode(),mtime=0));print(len(rows),o['guarded_matches'],hashlib.sha256(p.read_bytes()).hexdigest())
