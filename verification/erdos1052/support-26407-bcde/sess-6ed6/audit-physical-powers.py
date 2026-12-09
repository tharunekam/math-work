"""Independently check the compressed native replay against its public Git tree."""
from pathlib import Path
import hashlib,gzip,json,subprocess,re
path=Path(__file__).resolve().parent
compressed=(path/'full-replay.json.gz').read_bytes()
s=json.loads((path/'full-replay-summary.json').read_text());r=json.loads(gzip.decompress(compressed))
assert hashlib.sha256(compressed).hexdigest()==s['compressed_full_receipts_sha256']
repo=Path('/tmp/6ed6-pr1052');commit=s['source_commit'];tree={}
for line in subprocess.check_output(['git','-C',str(repo),'ls-tree','-rz',commit,'--','lemmas']).split(b'\0'):
 if line:
  meta,p=line.split(b'\t',1);tree[p.decode()]=meta.split()[2].decode()
meta=r['summary'];w=Path(meta['work_dir']);ordered=set();axioms=set()
assert meta['status']=='passed'
assert s['verified_unique_module_count']==meta['module_count']==len(r['checks'])==len(r['source_bindings'])==303
assert set(meta['verified'])==set(r['source_bindings'])
for k in r['checks']:
 n=k['module'];f=Path(n.replace('.','/')+'.lean')
 raw=(w/'sources'/f).read_bytes();assert tree['lemmas/'+str(f)]==k['source_git_blob']==r['source_bindings'][n]==hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
 assert hashlib.sha256(raw).hexdigest()==k['source_sha256']
 assert set(k['direct_project_dependencies'])<=ordered and n not in ordered;ordered.add(n)
 assert k['compile']['exit']==k['kernel']['exit']==0
 assert k['compile']['command'][-3:]==['-o',str(w/'objects'/f.with_suffix('.olean')),str(f)]
 assert k['kernel']['command'][-2:]==['-v',n]
 assert k['kernel']['output'].strip().endswith('replaying '+n)
 assert k['olean_sha256']==hashlib.sha256((w/'objects'/f.with_suffix('.olean')).read_bytes()).hexdigest()
 assert not re.search(r'\b(sorryAx|native_decide|admit|sorry|axiom)\b',raw.decode())
 for axlist in re.findall(r'depends on axioms:\s*\[([^\]]+)\]',k['compile']['output']):
  axioms.update(a.strip() for a in axlist.split(','))
assert axioms<={'propext','Classical.choice','Quot.sound'}
print('Verified',len(ordered),'commit-bound source blobs, topological order, exact command paths, 606 exit codes, source and object digests, and compressed receipt SHA-256.')
print('Declared axiom union:',sorted(axioms))
