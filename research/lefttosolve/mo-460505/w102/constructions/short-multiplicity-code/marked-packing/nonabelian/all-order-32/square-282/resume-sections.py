"""Resume a disjoint half-open board range from the last completed per-board receipt."""
import argparse,base64,hashlib,json,lzma,os,subprocess
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('start',type=int);p.add_argument('stop',type=int);p.add_argument('state',type=Path);a=p.parse_args()
 if not 0<=a.start<a.stop<=4458:p.error('range must lie in [0,4458)')
 work=a.state.resolve();work.mkdir(parents=True,exist_ok=True);os.chdir(work)
 inputs=['outside-checkpoint.cpp','double-host-layouts.cpp','fifteen-arrays.json','four-max-orbits.json','double-host-arrays.json','double-host-arrays.xz.b64']
 header=dict(start=a.start,stop=a.stop,sha256={f:sha((ROOT/f).read_bytes())for f in inputs})
 manifest=work/'run.json'
 if manifest.exists():assert json.loads(manifest.read_text())==header
 else:manifest.write_text(json.dumps(header,indent=2)+'\n')
 pack=lzma.decompress(base64.b64decode((ROOT/'double-host-arrays.xz.b64').read_bytes()))
 i=0
 for entry in json.loads((ROOT/'double-host-arrays.json').read_text()):
  b=pack[i:i+entry['bytes']];assert sha(b)==entry['sha256'];i+=len(b)
  Path(entry['path']).write_bytes(b)
 assert i==len(pack)
 X=json.loads((ROOT/'fifteen-arrays.json').read_text())[0][2]
 with open('four-max-input.txt','w')as out:
  for i,(H,n)in enumerate(json.loads((ROOT/'four-max-orbits.json').read_text())):print(i,*X,*H,file=out)
 start=a.start
 while start<a.stop:
  receipt=Path(f'segment-{start}.receipt');data=Path(f'segment-{start}.tsv')
  if not receipt.exists():break
  complete=[];size=0
  for s in receipt.read_bytes().splitlines(keepends=True):
   if not s.endswith(b'\n'):break
   v=list(map(int,s.split()));assert len(v)==5 and v[0]==start+len(complete) and size<=v[4];size=v[4];complete.append(s)
  if not complete:break
  assert data.stat().st_size>=size
  with data.open('r+b')as f:f.truncate(size)
  receipt.write_bytes(b''.join(complete));start+=len(complete)
 if start==a.stop:print('PASS range already complete',a.start,a.stop);return
 subprocess.run(['c++','-std=c++17','-O3',str(ROOT/'outside-checkpoint.cpp'),'-o','enumerate'],check=True)
 subprocess.run(['./enumerate','four-max-input.txt','marked-double-hosts.tsv',f'segment-{start}.tsv',str(start),str(a.stop),f'segment-{start}.receipt'],check=True)
 rows=Path(f'segment-{start}.receipt').read_text().splitlines();assert len(rows)==a.stop-start
 print('PASS completed',start,a.stop)
if __name__=='__main__':main()
