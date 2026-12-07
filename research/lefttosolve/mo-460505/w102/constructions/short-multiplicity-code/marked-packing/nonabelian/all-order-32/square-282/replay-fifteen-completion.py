"""Rebuild the full section-orbit census and the matching exclusions in a clean directory."""
import argparse,base64,hashlib,json,lzma,os,runpy,shutil,subprocess,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def run(*cmd):subprocess.run(cmd,check=True)
def decode(prefix):
 meta=json.loads((ROOT/(prefix+'.json')).read_text());data=lzma.decompress(base64.b64decode((ROOT/(prefix+'.xz.b64')).read_bytes()));at=0
 for ent in meta:
  b=data[at:at+ent['bytes']];at+=len(b);assert sha(b)==ent['sha256'];p=Path(ent['path']);assert not p.is_absolute()and '..'not in p.parts
  p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 assert at==len(data)
def main():
 parser=argparse.ArgumentParser();parser.add_argument('--rerun-search',action='store_true');args=parser.parse_args()
 with tempfile.TemporaryDirectory()as td:
  os.chdir(td)
  for name in ['quotient-sections.py','fifteen-arrays.json','four-max-orbits.json','quotient-original-boards.py','inside-pivot-axes.py','first-exterior-input.py','pattern-input.py','affine-roots.cpp','run-affine-frontier.py','outside-canonical-queue.cpp','double-host-layouts.cpp','checked-first-45-sections.tsv','completed-through-590.tsv','affine-input-final.tsv']:
   shutil.copyfile(ROOT/name,name)
  decode('double-host-arrays');decode('frontier-002');decode('frontier-003')
  orbit=runpy.run_path('quotient-original-boards.py')['classes']()
  assert orbit==json.loads((ROOT/'original-board-orbits.json').read_text()) and len(orbit)==1661
  done=set(range(591));lines=Path('completed-through-590.tsv').read_text().splitlines()
  def add(rec):
   rs=[list(map(int,s.split()))for s in rec.read_text().splitlines()];f=rec.with_suffix('.tsv').read_bytes()
   if rs:assert rs[-1][-1]==len(f)
   prev=0
   for src,nodes,leaves,n,last in rs:
    block=f[prev:last].decode().splitlines();assert len(block)==n and all(int(r.split()[0])==src for r in block)
    assert src not in done;done.add(src);lines.extend(block);prev=last
   return {r[0]for r in rs}
  for b,e in [(591,1900),(1900,3200),(3200,4458)]:add(Path('lanes')/f'{b}-{e}'/f'segment-{b}.receipt')
  processed=sum(bool(set(g)&done)for g in orbit);assert processed==1179
  jobs=json.loads((ROOT/'rank-six-exterior-queue.json').read_text())['lanes']
  for lane,queue in enumerate(jobs):
   ids=set()
   for ledger in sorted(Path('queues',str(lane)).glob('*.receipt')):ids|=add(ledger)
   assert ids==set(queue)
  assert all(set(g)&done for g in orbit) and len(lines)==470
  lib=runpy.run_path('quotient-sections.py');sym=lib['actions']()
  def key(r):return sha(json.dumps(lib['normalize'](r,sym),separators=(',',':')).encode())
  groups={key(r)for r in lines};cold={key(r)for r in Path('checked-first-45-sections.tsv').read_text().splitlines()}
  others={key(r)for r in Path('affine-input-final.tsv').read_text().splitlines()}
  assert len(groups)==16 and len(cold)==3 and len(others)==13 and not cold&others and cold|others==groups
  roots=0
  for k in others:
   d=Path('affine',k);c=json.loads((d/'complete.json').read_text());rows=(d/'roots.tsv').read_bytes()
   assert key((d/'input.tsv').read_text())==k and c['status']=='EXCLUDED'and sha(rows)==c['root_sha256']
   vals=[list(map(int,s.split()))for s in rows.splitlines()];assert len(vals)==c['roots']and all(len(v)==6 and v[0]==i and v[-1]==0 for i,v in enumerate(vals));roots+=len(vals)
  print('PASS recovered 4,458 source boards, 1,661 orbits, 470 mixed-source section rows, 16 section orbits,',roots,'journalled roots in 13 additional orbits.',flush=True)
  if not args.rerun_search:return
  X=json.loads(Path('fifteen-arrays.json').read_text())[0][2]
  with open('coordinates','w')as f:
   for j,(h,_)in enumerate(json.loads(Path('four-max-orbits.json').read_text())):print(j,*X,*h,file=f)
  Path('representatives').write_text(''.join(str(g[0])+'\n'for g in orbit))
  run('c++','-std=c++17','-O3','outside-canonical-queue.cpp','-o','census')
  run('./census','coordinates','marked-double-hosts.tsv','sections','0','4458','ledger','representatives')
  assert {int(r.split()[0])for r in Path('ledger').read_text().splitlines()}=={g[0]for g in orbit}
  assert {key(r)for r in Path('sections').read_text().splitlines()}==groups
  run(sys.executable,str(ROOT/'replay-first-exterior.py'))
  run(sys.executable,'run-affine-frontier.py','affine-input-final.tsv','cold-matching')
  assert all(json.loads((Path('cold-matching')/k/'complete.json').read_text())['status']=='EXCLUDED'for k in others)
  print('PASS fresh complete geometric replay, zero exterior realizations.')
if __name__=='__main__':main()
