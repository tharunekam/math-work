"""Search each uncovered signed historical guard against only the source AP clauses and replay every positive."""
from pathlib import Path
import gzip,hashlib,json,os,re,resource,subprocess,sys,tempfile,time
from original_ap_replay import verifier
here=Path(__file__).resolve().parent;ap=here.parent;repo=Path(sys.argv[1]).resolve()
part=int(sys.argv[2]);width=int(sys.argv[3]);assert width==12 and 0<=part<width
out=Path('receipts').resolve();out.mkdir(exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
formula=repo/'research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf'
data=formula.read_bytes();assert sha(data)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
floor=here/'fleet-floor-1188.json';floorbytes=floor.read_bytes();assert git(floorbytes)=='1e8e672a1799fe7f737b0082ee5924161e287bf7'
covered=set(json.loads(floorbytes)['combined_ids']);assert len(covered)==1188
cover=ap.parent/'historical-six/HistoricalCover.lean';text=cover.read_bytes();assert git(text)=='858730a9e0d947ca88c10b054d97980925d7640e'
trees={}
for name,line in re.findall(r'(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)',text.decode()):
 tokens=re.findall(r'\(|\)|\.split|\.leaf|part\d+|\d+',line)
 assert ''.join(tokens)==''.join(line.split())
 it=iter(tokens)
 def parse():
  t=next(it)
  if t=='.leaf':return None
  if t in trees:return trees[t]
  assert t=='(' and next(it)=='.split'
  v=int(next(it))+1;yes=parse();no=parse();assert next(it)==')'
  return (v,yes,no)
 trees[name]=parse();assert next(it,None) is None
guards=[]
def traverse(t,g):
 if t is None:guards.append(tuple(g));return
 v,y,n=t;traverse(y,g+[v]);traverse(n,g+[-v])
traverse(trees['historicalTree'],[]);assert len(guards)==2191

ids=[i for i in range(1200,1801)if i not in covered];assert len(ids)==181
# Interleave contiguous historical parents across independent workers.
chosen=ids[part::width];assert len(chosen) in (15,16)
replay=verifier(data)
original_rows=[tuple(map(int,l.split()[:-1])) for l in data.decode().splitlines()[1:]]
native=(ap/'hitting.cpp').read_bytes();assert git(native)=='a18ccffcfde901f82e1cb84aeba3ce9dbfadaf74'
maker=ap/'make_tree.py';assert git(maker.read_bytes())=='33e64fc74542c097728ce23fc26ada4007bee613'
positive=[];unknown=[];limited=[];tot=0;conflicts=0
with tempfile.TemporaryDirectory()as td:
 d=Path(td);(d/'hitting.cpp').write_bytes(native);subprocess.run([sys.executable,str(maker)],cwd=d,check=True)
 cpp=d/'hitting_tree.cpp';s=cpp.read_text();assert s.count('proof_words>250000')==1
 sentinel='if(edge<0)throw std::logic_error("satisfying branch cannot yield refutation");'
 assert s.count(sentinel)==1
 cpp.write_text(s.replace('proof_words>250000','proof_words>2000000').replace(sentinel,'if(edge<0)return;'));producer=sha(cpp.read_bytes())
 subprocess.run(['g++','-O3','-std=c++20',str(cpp),'-o',str(d/'original-ap')],check=True)
 for i in chosen:
  g=guards[i];(d/'guard').write_text(' '.join(map(str,g))+'\n')
  proof=d/'hitting-certificate.bin';proof.unlink(missing_ok=True)
  def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
  t=time.monotonic();p=subprocess.run([str(d/'original-ap'),str(formula),'30','cube','guard'],cwd=d,text=True,capture_output=True,preexec_fn=no_core)
  rr=dict(canonical_id=i,guard=g,full_floor_sha=git(floorbytes),source_roster_git=git(text),formula_sha256=sha(data),producer_sha256=producer,seconds_budget=30,ordinal_budget=2000000,exit=p.returncode,stdout=p.stdout[-1000:],stderr=p.stderr[-500:],seconds=round(time.monotonic()-t,3),source_checked=False)
  if p.returncode==20:
   b=proof.read_bytes();a=replay(b,g);gz=gzip.compress(b,6,mtime=0);(out/f'{i}.u16.gz').write_bytes(gz);rr.update(source_checked=True,original_proof=a,original_ordinal_sha256=sha(b),compressed_sha256=sha(gz));positive.append(i);tot+=a['nodes'];conflicts+=a['true_conflicts']
  elif p.returncode==10:
   red=set(map(int,next(l for l in p.stdout.splitlines()if l.startswith('model red')).split()[2:]));truth=lambda v:(abs(v)in red)==(v>0);assert all(map(truth,g)) and all(any(map(truth,row))for row in original_rows)
   rr['satisfying_original_model']=sorted(red)
  elif p.returncode==0 and 'UNKNOWN' in p.stdout:unknown.append(i)
  elif 'bounded proof output exceeded' in p.stderr:limited.append(i)
  else:raise RuntimeError((i,p.returncode,p.stdout[-400:],p.stderr[-400:]))
  (out/f'{i}.json').write_text(json.dumps(rr,indent=2)+'\n');print(i,rr['exit'],rr.get('original_proof',{}),flush=True)
 doc=dict(checkout=os.environ['GITHUB_SHA'],baseline_commit='3a6b65cf4a95af6ca10903bb4011d1ac63d0abd5',baseline_blob=git(floorbytes),baseline_count=1188,allocation=[1200,1800],selected=chosen,positive=positive,unknown=unknown,certificate_cap=limited,original_ap_nodes=tot,new_original_conflicts=conflicts,whole_H4_proved=False)
 (out/'scope.json').write_text(json.dumps(doc,indent=2)+'\n')
