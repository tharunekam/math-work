"""Independently check all packed branches and only the enumerated original source clauses."""
from pathlib import Path
import hashlib,json,re,sys
p=Path(sys.argv[1]);f=Path(sys.argv[2]);red=Path(sys.argv[3]); cfg=json.loads(red.read_bytes()); nxt=isinstance(cfg,dict)
raw=f.read_bytes(); sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(raw)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[tuple(map(int,l.split()[:-1])) for l in raw.splitlines()[1:]];assert len(rows)==21602
mapping={}
for m,base,sgn in [(2,0,-1),(16,38642,1)]:
 for d in range(1,277//m+1):
  for a in range(278-m*d):
   code=base+278*(d-1)+a
   idx=len(mapping)
   assert rows[idx]==tuple(sgn*(a+t*d+1) for t in range(m+1))
   mapping[code]=idx
for d in range(1,140):
 idx=len(mapping);assert rows[idx]==(-(279-2*d),-(279-d));mapping[43646+d-1]=idx
for k,c in [(43785,(-278,)),(43786,(-277,)),(43787,tuple(range(262,277)))]:
 idx=len(mapping);assert rows[idx]==c;mapping[k]=idx
assert len(mapping)==len(rows)
text=p.read_text()
chosen=re.search('^def guard(?:17)? : List Lit := (.*)$',text,re.M)[1]
guard=[(int(i)+1)*(1 if b=='true' else -1) for i,b in re.findall(r'\((\d+), (true|false)\)',chosen)]
assert guard==(cfg['reduced'] if nxt else cfg[1]['reduced'])
tape=re.search('^private def certificate : Certificate := (.*)$',text,re.M)[1]
tokens=re.findall(r'\.split|\.leaf|[(),\[\]]|\d+',tape);assert ''.join(tokens)==re.sub(r'\s','',tape)
it=iter(tokens);count={'leaves':0,'forks':0,'geometric_rows':0,'largest_ticket':0,'maximum_depth':0}
def expect(x):assert next(it)==x
def parse(path):
 expect('(');k=next(it)
 if k=='.split':
  v=int(next(it))+1;assert 1<=v<=278 and -v not in path+guard and v not in path+guard
  count['forks']+=1;parse(path+[v]);parse(path+[-v])
 else:
  assert k=='.leaf';expect('[');entries=[]
  while True:
   entries.append(int(next(it)));sep=next(it)
   if sep==']':break
   assert sep==','
  known=set(guard+path)
  completed=False
  for j,code in enumerate(entries):
   c=rows[mapping[code]]
   possible=[v for v in c if -v not in known]
   if not possible:
    assert j+1==len(entries);completed=True;break
   assert len(possible)==1;known.add(possible[0])
  assert completed
  count['leaves']+=1;count['geometric_rows']+=len(entries);count['largest_ticket']=max(count['largest_ticket'],len(entries));count['maximum_depth']=max(count['maximum_depth'],len(path))
 expect(')')
parse([]);assert next(it,None) is None
expectation=(cfg['original_replay']['leaves'],cfg['original_replay']['forks'],cfg['original_replay']['rows']) if nxt else (559,558,39442)
assert tuple(count[k] for k in ['leaves','forks','geometric_rows'])==expectation
print(json.dumps(dict(verified=True,guard=guard,source_formula_sha256=sha(raw),numeric_lean_source_sha256=sha(p.read_bytes()),**count),indent=2))
