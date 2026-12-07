from pathlib import Path
from collections import Counter
from itertools import combinations
import json,re,hashlib
S=198
seed=[tuple(map(int,l.split())) for l in open('seed.txt')]
L={n for n,*_ in seed};B={n for n,x,y,w,h in seed if x in (0,S-w) or y in (0,S-h)};C={40,43,47,51};I=L-B
assert len(L)==32 and len(B)==14 and C<=B and len(I)==18
assert sum(n*(n+1) for n in L)==S*S
D=[tuple(map(int,l.split())) for l in open('domains.txt')]
assert len(D)==len(set(D))==11791
assert all(set(d[:4])==C and d[5] in B-C and d[6] in I and d[7] in I and d[6]<d[7] and d[8]>0 for d in D)
assert all(d[0]==min(C) and d[1]<d[3] and 0<=d[4]<16 for d in D)
A={int(i):(int(n),int(p)) for i,n,p in (l.split() for l in open('audit.log'))}
assert len(A)==512 and all(D[i][-1]==p for i,(n,p) in A.items())
assert Path('audit.exit').read_text().strip()=='0'
assert Path('audit.err').read_text().strip()=='impossible=1185 arithmetic=345 feasible=342 rows=11791 partitions=185185 frames=230756'
perimeter=Counter()
for old in B-C:
 for a,b in combinations(I,2):
  K=B-{old}|{a,b}; need=4*S-sum(K)-sum(C)-4
  perimeter['possible' if 0<=need<=len(K)-4 else 'impossible']+=1
assert perimeter=={'possible':345,'impossible':1185}
assert len({d[5:8] for d in D})==342 and sum(d[-1] for d in D)==185185

def verify_frame(path,domain):
 rows=[tuple(map(int,l.split())) for l in path.read_text().splitlines()]
 c=domain[:4];rot=domain[4];K=B-{domain[5]}|{domain[6],domain[7]}
 assert len(rows)==15 and {n for n,*_ in rows}==K
 cells=set()
 for n,x,y,w,h in rows:
  assert sorted([w,h])==[n,n+1] and 0<=x<=S-w and 0<=y<=S-h
  assert x==0 or y==0 or x+w==S or y+h==S
  if n in C:
   j=c.index(n);assert w==n+(rot>>j&1) and h==2*n+1-w
   assert x==(S-w if j in (1,2) else 0) and y==(S-h if j>=2 else 0)
  for u in range(x,x+w):
   for v in range(y,y+h):
    assert (u,v) not in cells;cells.add((u,v))
 assert all((x,y) in cells for x in range(S) for y in (0,S-1))
 assert all((x,y) in cells for y in range(S) for x in (0,S-1))
 assert len(cells)+sum(n*(n+1) for n in L-K)==S*S
 return len(cells)

def final(p):
 e=p.with_suffix('.exit')
 if not e.exists() or e.read_text().strip()!='0':return None
 s=p.read_text();r=re.search(r'^FINAL (.*)$',s,re.M)
 if not r:return None
 return {k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',r[1])}

cnt=Counter();r_cnt=Counter();complete=[];invalid=[];unknown_files=set();pending=[];covered_cells=0
for p in sorted(Path('logs').glob('*.log')):
 i=int(p.stem);d=final(p)
 if d is None:invalid.append(i);continue
 assert d['idx']==i and d['tried']==A[i][0] and d['solved']==0
 assert d['tried']==d['linebad']+d['failed']+d['unknown'] and d['pass']==d['failed']+d['unknown']
 cnt.update({k:v for k,v in d.items() if k!='idx'})
 replay=re.findall(r'UNKNOWN frame=(\d+)\n(.*?)END\n',p.read_text(),re.S)
 assert len(replay)==d['unknown']
 all_done=True
 for rank,geom in replay:
  name=f'{i}-{rank}';assert name not in unknown_files and 1<=int(rank)<=d['tried'];unknown_files.add(name)
  f=Path('deferred')/(name+'.txt');assert f.read_text()==geom
  covered_cells+=verify_frame(f,D[i]);q=Path('replay_logs')/(name+'.log');rd=final(q) if q.exists() else None
  if rd is None or rd['unknown'] or rd['solved'] or rd['failed']!=1:pending.append(name);all_done=False;continue
  assert rd['tried']==rd['pass']==1 and rd['linebad']==0;r_cnt.update(rd)
 if all_done:complete.append(i)
assert unknown_files=={p.stem for p in Path('deferred').glob('*.txt')}
# Check known positive control with direct cells and original seven labels.
control=Path('control.log').read_text().splitlines();rows=[tuple(map(int,l.split())) for l in control[1:-1]];cells=set()
assert {n for n,*_ in rows}=={2,3,4,5,6,7,9}
for n,x,y,w,h in rows:
 assert sorted([w,h])==[n,n+1] and 0<=x<=16-w and 0<=y<=16-h
 for u in range(x,x+w):
  for v in range(y,y+h):assert (u,v) not in cells;cells.add((u,v))
assert len(cells)==256
summary=dict(arithmetic_domains=1530,perimeter_impossible=1185,side_partition_impossible=3,oriented_domains=11791,partitions=185185,independent_audited_domains=len(A),completed_domains=sorted(complete),invalid_domains=sorted(invalid),initial_counts=dict(cnt),replay_counts=dict(r_cnt),pending_replays=pending,verified_deferred_frames=len(unknown_files),verified_deferred_boundary_cells=covered_cells,control_cells=len(cells),excluded_frames=cnt['linebad']+cnt['failed']+r_cnt['failed'],remaining_domains=11791-len(complete))
Path('summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({k:v for k,v in summary.items() if k!='completed_domains'},indent=2));print('completed_domains',len(complete))
