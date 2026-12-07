"""Process one immutable exterior source queue in small, resumable batches."""
import argparse,fcntl,hashlib,json,os,subprocess,tempfile
from pathlib import Path
BASE=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('lane',type=int,choices=range(3));p.add_argument('state',type=Path);a=p.parse_args()
 state=a.state.resolve();state.mkdir(exist_ok=True,parents=True);os.chdir(BASE)
 lock=(state/'lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 names=['outside-canonical-queue.cpp','double-host-layouts.cpp','rank-six-exterior-queue.json','four-max-input.txt','marked-double-hosts.tsv','original-board-orbits.json']
 manifest={'lane':a.lane,'sha256':{n:sha(Path(n).read_bytes())for n in names}}
 dest=state/'manifest.json'
 if dest.exists():assert json.loads(dest.read_text())==manifest
 else:dest.write_text(json.dumps(manifest,indent=2)+'\n')
 queue=json.loads(Path('rank-six-exterior-queue.json').read_text())['lanes'][a.lane]
 with tempfile.TemporaryDirectory()as td:
  exe=Path(td)/'solver';subprocess.run(['c++','-std=c++17','-O3','outside-canonical-queue.cpp','-o',str(exe)],check=True)
  completed=set()
  for group in sorted(state.glob('batch-*.receipt')):
   if '.tmp' in group.name:continue
   rows=group.read_bytes().splitlines(keepends=True);last=0;doc=[];files=group.with_suffix('.tsv')
   for s in rows:
    if not s.endswith(b'\n'):break
    v=list(map(int,s.split()));assert len(v)==5 and v[0]in queue and v[0]not in completed and v[4]>=last
    completed.add(v[0]);last=v[4];doc.append(s)
   with files.open('r+b')as f:assert f.seek(0,2)>=last;f.truncate(last)
   group.write_bytes(b''.join(doc))
  remaining=[i for i in queue if i not in completed];bid=len(list(state.glob('batch-*.receipt')))
  for j in range(0,len(remaining),8):
   tasks=remaining[j:j+8];records=state/f'batch-{bid:04}.receipt';data=records.with_suffix('.tsv');job=Path(td)/'sources'
   job.write_text(''.join(str(x)+'\n'for x in tasks));assert not records.exists()
   subprocess.run([str(exe),'four-max-input.txt','marked-double-hosts.tsv',str(data),'0','4458',str(records),str(job)],check=True)
   rows=records.read_text().splitlines();assert [int(s.split()[0])for s in rows]==sorted(tasks);bid+=1
  print('PASS entire lane',a.lane,len(queue),flush=True)
if __name__=='__main__':main()
