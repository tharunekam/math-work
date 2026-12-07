"""Recheck one frozen all-author snapshot against the Green proof and all registered ancestors."""
from datetime import datetime,timezone
from pathlib import Path
import gzip,hashlib,json,re,subprocess,sys,tempfile
W=Path(__file__).resolve().parents[1]
D=W/'clearance-0143'
S=W.parent/'dec6-registry/next-leaf-reads'/('clearance-'+sys.argv[1])
def js(p):return json.loads(p.read_bytes())
def rows(p):
    if not p.exists():return []
    return [json.loads(l) for l in p.read_text().splitlines() if l.endswith('}')]
R=js(S/'clearance-roster.json')
heads={(r['number'],r['headSha']) for r in R['rows']}
target=js(W/'partition/verification.json')['problem'];parts=target.split('.')
anc={'proofs/'+'.'.join(parts[:j])+'.lean' for j in range(2,len(parts)+1) if j==2 or parts[j-1].startswith('H')}
def marked(p):return p in anc or p.startswith(('proofs/'+target+'.','reductions/'+target+'.'))
covered={};matches={};families={};dirs={};source={}
def save(k,method,binding,paths):
    if k in heads:
        covered[k]=[method,binding];matches[k]=sorted(p for p in paths if marked(p))
for v in rows(S/'clearance-all-paths.jsonl'):
    if v.get('exact') and v['source']==v['tip']:save((v['pr'],v['source']),'exact_original_patch',v['sha256'],v['filenames'])
for p in [S/'gh-recovery.json']:
    if p.exists():
        for v in js(p)['rows']:
            assert len(v['files'])==v['changed_files']
            save((v['pr'],v['head']),'two_sided_original_rest',v['base'],[x for r in v['files']for x in r if x])
for nm in ['original-sources.jsonl','original-tree-results.jsonl']:
    for r in rows(S/nm):
        d=r.get('folders',r.get('source_directories',{}))
        if all(f in d for f in ['proofs','reductions']):source[r['pr'],r['head']]={f:d[f]for f in ['proofs','reductions']}
p=S/'reused-immutable-trees.json'
if p.exists():
    inherited=js(p)
    if isinstance(inherited,dict): inherited=inherited['rows']
    for r in inherited:
        h=r['head']; evidence=r.get('source',r.get('binding',r.get('evidence',r.get('prior'))))
        if not evidence:continue
        d=next((x for x in evidence if isinstance(x,dict) and 'proofs'in x and 'reductions'in x),{})
        if d:source[r['pr'],h]={f:d[f]for f in ['proofs','reductions']}
for n in ['small-family-dirs.jsonl','green-filename-coverage.jsonl','adjacent-source-directories.jsonl']:
    for v in rows(D/n):dirs[v['oid']]=v['names']
def pending():
    return sorted({oid for k,tree in source.items()if k in heads and k not in covered for oid in tree.values()if oid not in dirs})
need=pending()
pat=re.compile(rb'(?:100644|100755|120000|40000) (Green14\.W_3_15\.[^\x00]+)\x00')
with tempfile.TemporaryDirectory(dir=D)as t:
    repo=Path(t)
    subprocess.run(['git','init','-q','--bare',t],check=True)
    alt=[S/'partial.git',W.parent/'dec6-registry/oma.git',D/'root-and-tree-cache.git',W.parent/'dec6-registry/next-leaf-reads/clearance-0214/partial.git']
    (repo/'objects/info/alternates').write_text(''.join(str(x/'objects')+'\n'for x in alt if x.is_dir()))
    git=['git','--no-lazy-fetch','-C',t]
    def scan(oid):
        p=subprocess.run(git+['cat-file','tree',oid],capture_output=True)
        if p.returncode:return False
        raw=p.stdout; assert hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==oid
        dirs[oid]=[m[1].decode()for m in pat.finditer(raw)]
        with (D/'adjacent-source-directories.jsonl').open('a')as f:f.write(json.dumps(dict(oid=oid,names=dirs[oid],method='original_full_git_tree'))+'\n')
        return True
    need=[oid for oid in need if not scan(oid)]
    for i in range(0,len(need),6):
        batch=need[i:i+6]
        r=subprocess.run(git+['-c','pack.threads=1','fetch','--quiet','--no-tags','--no-auto-gc','--no-write-fetch-head','--filter=blob:none','--depth=1','--stdin','https://github.com/lefttosolve2/open-math-agents.git'],input=('\n'.join(batch)+'\n').encode(),capture_output=True,timeout=120)
        for oid in batch:scan(oid)
for k,d in source.items():
    if k not in covered and all(h in dirs for h in d.values()):save(k,'hash_verified_directory_names',d,[f+'/'+n for f,oid in d.items()for n in dirs[oid]])
record={'at':datetime.now(timezone.utc).isoformat(),'interval':R['query'],'target':target,'versions':len(heads),'completed':len(covered),'unresolved':[list(k)for k in sorted(heads-covered.keys())],'guarded_matches':[[*k,v]for k,v in matches.items()if v],'roster_sha256':hashlib.sha256((S/'clearance-roster.json').read_bytes()).hexdigest(),'bindings':[[*k,*v]for k,v in sorted(covered.items())]}
out=D/('green-post-'+sys.argv[1]+'.json.gz');out.write_bytes(gzip.compress((json.dumps(record,separators=(',',':'))+'\n').encode(),mtime=0))
print(len(covered),len(heads),record['guarded_matches'],out,hashlib.sha256(out.read_bytes()).hexdigest(),flush=True)
