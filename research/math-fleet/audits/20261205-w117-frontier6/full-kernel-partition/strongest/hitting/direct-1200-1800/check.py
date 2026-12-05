"""Check still-open signed historical guards with the inherited exact AP search and independent original row replay."""
from pathlib import Path
import gzip,hashlib,json,os,resource,shutil,subprocess,sys,tempfile,time
here=Path(__file__).resolve().parent;source=here.parent;repo=source.parents[2]
roster=Path(sys.argv[1]);states=Path(sys.argv[2]);pending=Path(sys.argv[3]);limit=int(sys.argv[4]);seconds=int(sys.argv[5])
raw_formula=(repo/'input/inputs/formula.cnf').read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(raw_formula)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
# Preserve the independent clause-level arithmetic walker used on the earlier original five-red proof.
program=(source/'four_red_entailed.py').read_text()
scope={'__file__':str(source/'four_red_entailed.py')}
exec(program[:program.index('with tempfile.TemporaryDirectory() as td:')],scope)
guards=json.loads(roster.read_bytes());states0=json.loads(states.read_bytes());patterns=json.loads(pending.read_bytes())['rows'];exclude={i for q in patterns for i in q['possible_ids']}
assert len(guards)==2191==len(states0)
ids=sorted((i for i in range(1200,1801)if states0[i] and i not in exclude),key=lambda i:(-sum(x>0 for x in states0[i]),-len(states0[i]),-len(guards[i]),i))[:limit]
with tempfile.TemporaryDirectory(dir='/dev/shm')as loc:
 d=Path(loc);(d/'hitting.cpp').write_bytes((source/'hitting.cpp').read_bytes())
 subprocess.run([sys.executable,str(source/'make_tree.py')],cwd=d,check=True)
 c=d/'hitting_tree.cpp';cpp=c.read_text();assert 'proof_words>250000' in cpp
 subprocess.run(['g++','-O3','-std=c++20',str(c),'-o',str(d/'original-ap')],check=True)
 (d/'original.cnf').write_bytes(raw_formula)
 for i in ids:
  f=here/f'{i}.json'
  if f.exists() and json.loads(f.read_bytes())['seconds_budget']>=seconds:continue
  g=guards[i];(d/'guard').write_text(' '.join(map(str,g))+'\n');certificate=d/'hitting-certificate.bin';certificate.unlink(missing_ok=True)
  start=time.monotonic();p=subprocess.run([str(d/'original-ap'),'original.cnf',str(seconds),'cube','guard'],cwd=d,capture_output=True,text=True,preexec_fn=scope['no_core'])
  rec=dict(canonical_id=i,guard=g,guard_order_sha256=sha(roster.read_bytes()),source_roster_git='858730a9e0d947ca88c10b054d97980925d7640e',formula_sha256=sha(raw_formula),producer_sha256=sha(c.read_bytes()),seconds_budget=seconds,seconds=round(time.monotonic()-start,3),exit=p.returncode,stdout=p.stdout[-600:],stderr=p.stderr[-480:],source_checked=False)
  if p.returncode==20:
   cbytes=certificate.read_bytes();verified=scope['replay'](cbytes,g);packed=gzip.compress(cbytes,6,mtime=0);(here/f'{i}.u16.gz').write_bytes(packed);rec.update(source_checked=True,original_ordinal_sha256=sha(cbytes),compressed_sha256=sha(packed),original_proof=verified)
  if p.returncode==10:
   model=next(s for s in p.stdout.splitlines() if s.startswith('model red'))
   red=set(map(int,model.split()[2:]));truth=lambda literal:(abs(literal) in red)==(literal>0)
   assert all(map(truth,g)) and all(any(map(truth,row)) for row in scope['rows'])
   rec['satisfying_original_model']=sorted(red)
  f.write_text(json.dumps(rec,indent=2)+'\n');print(i,p.returncode,rec.get('original_proof'),flush=True)
