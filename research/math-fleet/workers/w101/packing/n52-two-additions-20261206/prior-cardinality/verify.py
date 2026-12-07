import json,re, pathlib,collections, hashlib
S=198;seed=[tuple(map(int,l.split())) for l in open('seed.txt')];L={t[0] for t in seed};B={n for n,x,y,w,h in seed if x in (0,S-w) or y in (0,S-h)};C={40,43,47,51};I=L-B
assert len(L)==32 and sum(n*(n+1) for n in L)==S*S
assert min(B-C)==28 and sorted(B-C)[1]==31 and max(I)==45
# All 810 smaller families: baseline min perimeter 789, at most 9 extra long sides after two removals and one addition.
assert sum(B)+sum(C)+4==789 and 789-28-31+45+9==784 < 792
rows=[list(map(int,l.split())) for l in open('domains.txt')];assert len(rows)==len(set(tuple(r) for r in rows))==1623
expected={int(i):(int(f),int(p)) for i,f,p in (l.split() for l in open('audit.log'))};assert len(expected)==1623
assert pathlib.Path('audit.exit').read_text().strip()=='0'
sums=collections.Counter();deferred=set()
for i,row in enumerate(rows):
 p=pathlib.Path('logs')/str(i);assert p.with_suffix('.exit').read_text().strip()=='0'
 text=p.with_suffix('.log').read_text();counts={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',text.splitlines()[-1])}
 assert counts['idx']==i and counts['solved']==0 and counts['tried']==counts['linebad']+counts['pass'] and counts['pass']==counts['failed']+counts['unknown']
 assert expected[i]==(counts['tried'],row[-1]);sums.update(counts)
 frames=re.findall(r'^UNKNOWN frame=(\d+)\n(.*?)^END$',text,re.M|re.S);assert len(frames)==counts['unknown']
 for rank,data in frames:
  q=pathlib.Path('replays')/f'{i}-{rank}';assert q.with_suffix('.txt').read_text()==data;assert q.with_suffix('.exit').read_text().strip()=='0'
  rects=[tuple(map(int,l.split())) for l in data.splitlines()];assert len(rects)==15 and {t[0] for t in rects}==B|{row[5]}
  assert {n for n,x,y,w,h in rects if x in (0,S-w) and y in (0,S-h)}==set(row[:4])
  cells=set()
  for n,x,y,w,h in rects:
   assert sorted([w,h])==[n,n+1] and 0<=x<=S-w and 0<=y<=S-h and (x in (0,S-w) or y in (0,S-h))
   a={(xx,yy) for xx in range(x,x+w) for yy in range(y,y+h)};assert not a&cells;cells|=a
  assert all((i,0) in cells and (i,S-1) in cells and (0,i) in cells and (S-1,i) in cells for i in range(S))
  rc={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',q.with_suffix('.log').read_text().splitlines()[-1])};assert rc['tried']==1 and rc['failed']==1 and rc['unknown']==rc['solved']==0;deferred.add(str(q));sums['replay_nodes']+=rc['nodes']
assert len(deferred)==sums['unknown']==12
control=[tuple(map(int,l.split())) for l in open('control.log').read().splitlines()[1:-1]]
cc=collections.Counter((x+i,y+j) for n,x,y,w,h in control for i in range(w) for j in range(h));assert set(cc)=={(x,y) for x in range(16) for y in range(16)} and set(cc.values())=={1}
assert sums['tried']==7466438
summary=dict(sums);summary.pop('idx');summary.update(dict(domains=1623,independent_frame_mismatches=0,unresolved=0,control_cells=256,replayed=len(deferred),smaller_arithmetic_exclusions=810));print(json.dumps(summary,indent=2));json.dump(summary,open('summary.json','w'),indent=2)
