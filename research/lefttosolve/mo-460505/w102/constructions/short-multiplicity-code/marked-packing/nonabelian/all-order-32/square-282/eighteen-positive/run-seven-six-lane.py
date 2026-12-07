"""Resume the seven-full, rank-six radial census for nondegenerate quotient ranks 8–10."""
import argparse,fcntl,hashlib,json,os,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def structures(path):
 s=iter(path.read_text().splitlines())
 for header in s:
  j,k,b,r,n,w,rad,d=map(int,header.split());rest=[next(s)for _ in range(b+r+rad)];yield (j,k),r,[header,*rest]
def main():
 p=argparse.ArgumentParser();p.add_argument('lane',type=int,choices=[0,1,2]);p.add_argument('state',type=Path);args=p.parse_args();state=args.state.resolve();state.mkdir(parents=True,exist_ok=True);os.chdir(ROOT)
 lock=(state/'lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 groups={(j,k):(r,lines)for (j,k),r,lines in structures(Path('all-rank-six-seven.txt'))if r<=10};N=len(groups)
 prior={}
 for f in ['seven-R8-exact.tsv','seven-R9-0000.tsv']:
  for line in Path(f).read_text().splitlines():
   v=list(map(int,line.split()))
   if len(v)==8:prior[tuple(v[:2])]=v
 ids=[q for q in groups if q not in prior][args.lane::3]
 assert sum(v[-1]for v in prior.values())==0 and len(prior)==53
 names=['six-radial-census.cpp','signed-edge-conflicts.hpp','all-rank-six-seven.txt','seven-R8-exact.tsv','seven-R9-0000.tsv']
 md=dict(lane=args.lane,models=len(ids),source_sha256={f:sha(Path(f).read_bytes())for f in names},premade=len(prior),nondegenerate_le_10=N)
 manifest=state/'manifest.json'
 if manifest.exists():assert json.loads(manifest.read_text())==md
 else:manifest.write_text(json.dumps(md,indent=2)+'\n')
 receipts=state/'results.tsv';done=set();valid=[]
 if receipts.exists():
  for line in receipts.read_bytes().splitlines(keepends=True):
   if not line.endswith(b'\n'):break
   v=list(map(int,line.split()));q=tuple(v[:2]);assert len(v)==8 and q in ids and q not in done;valid.append(line);done.add(q)
  receipts.write_bytes(b''.join(valid))
 with tempfile.TemporaryDirectory()as tmp:
  exe=Path(tmp)/'check';subprocess.run(['c++','-O3','-std=c++17','six-radial-census.cpp','-o',str(exe)],check=True)
  rem=[q for q in ids if q not in done]
  # Group by R so the quotient geometry can remain cached across a batch.
  rem.sort(key=lambda q:(groups[q][0],q))
  for off in range(0,len(rem),64):
   batch=rem[off:off+64];inp=Path(tmp)/'systems';inp.write_text(''.join(s+'\n'for q in batch for s in groups[q][1]))
   wit=state/('witnesses-'+str(batch[0][0])+'-'+str(batch[0][1])+'.tsv')
   with receipts.open('ab',buffering=0)as ledger:
    child=subprocess.Popen([str(exe),str(inp),str(wit)],stdout=subprocess.PIPE);ix=0
    for l in child.stdout:
     v=list(map(int,l.split()))
     if len(v)==6:continue
     assert len(v)==8 and tuple(v[:2])==batch[ix];ix+=1;ledger.write(l)
    assert child.wait()==0 and ix==len(batch)
 print('PASS lane',args.lane,len(ids),flush=True)
if __name__=='__main__':main()
