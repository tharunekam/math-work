"""Share genuinely source-valid unit deductions above binary forks in an existing original-row certificate."""
from pathlib import Path
from collections import Counter
from dataclasses import dataclass,field
import gc,hashlib,json,re,sys,time
D=Path(__file__).resolve().parent;R=D.parents[1];sha=lambda b:hashlib.sha256(b).hexdigest()
frm=R/'input/inputs/formula.cnf';assert sha(frm.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[tuple(map(int,line.split()[:-1])) for line in frm.read_bytes().splitlines()[1:]];keys=[]
for m,k in [(2,0),(16,38642)]:
 for d in range(1,277//m+1):keys.extend(k+278*(d-1)+a for a in range(278-m*d))
keys+=list(range(43646,43788));assert len(keys)==len(rows);G={}
for key,row in zip(keys,rows):
 sign=row[0]>0;assert all((x>0)==sign for x in row);G[key]=(sign,sum(1<<(abs(x)-1) for x in row))
def state(g):return (sum(1<<(i-1) for i in g if i>0),sum(1<<(-i-1) for i in g if i<0))
def first(s):return (s&-s).bit_length()-1
def levels(k,r,b):
 pol,mask=G[k];free=mask^(mask&(b if pol else r));return pol,free
@dataclass(slots=True)
class T:
 v:int=0
 codes:tuple=()
 y:object=None
 n:object=None
 count:Counter=field(default_factory=Counter)
def target(src):
 text=src.read_text();tapes=dict(re.findall(r'^private def tape_closed_([yn]+) : Tree := (.*)$',text,re.M))
 joins={name:(int(v)+1,y,n) for name,v,y,n in re.findall(r'^theorem closed_([yn]+|root) : Excluded [^\n]+ :=\n  fork _ ([0-9]+) closed_([yn]+) closed_([yn]+)',text,re.M)}
 def recover(tag):
  if tag in joins:
   v,a,b=joins[tag];y=recover(a);n=recover(b);return T(v,(),y,n,y.count+n.count)
  tok=iter(re.findall(r'\.split|\.leaf|\(|\)|\d+',tapes[tag]))
  def read():
   assert next(tok)=='(';what=next(tok)
   if what=='.split':
    v=int(next(tok))+1;y=read();n=read();res=T(v,(),y,n,y.count+n.count)
   else:
    assert what=='.leaf';size=int(next(tok));bits=int(next(tok));ks=[]
    for _ in range(size):ks.append(bits%65536);bits>>=25
    assert bits==0;res=T(codes=tuple(ks),count=Counter(ks))
   assert next(tok)==')';return res
  root=read();assert next(tok,None) is None;return root
 root=recover('root')
 guard=[(int(v)+1)*(1 if c=='true' else -1) for v,c in re.findall(r'\((\d+), *(true|false)\)',re.search(r'^def guard : List Lit := (.*)$',text,re.M)[1])]
 return root,guard
def process(root,guard,threshold):
 result=[];stats=Counter()
 def search(t,r,b):
  if r&b:
   i=first(r&b);stats['literal_clashes']+=1;return ['x',i]
  tape=[]
  if t.v:
   # A candidate row must recur in the original descendant proofs and must be unit at this very node.
   pending=[k for k,c in sorted(t.count.items(),key=lambda x:(-x[1],x[0])) if c>=threshold]
   while pending:
    later=[];changed=False
    for k in pending:
     pol,free=levels(k,r,b);known=r if pol else b
     if not free:
      stats['early_source_conflicts']+=1;stats['row_visits']+=len(tape)+1;return ['l',tape+[k]]
     if free&known:continue
     if free&(free-1):later.append(k);continue
     v=first(free);tape.append(k|(v<<16));changed=True
     if pol:r|=free
     else:b|=free
    if not changed:break
    pending=later
   stats['row_visits']+=len(tape);stats['shared_unit_visits']+=len(tape);stats['forks']+=1
   v=t.v-1;y=search(t.y,r|(1<<v),b);n=search(t.n,r,b|(1<<v));return ['b',v,tape,y,n]
  for k in t.codes:
   pol,free=levels(k,r,b);known=r if pol else b
   if not free:
    stats['ordinary_source_conflicts']+=1;stats['row_visits']+=len(tape)+1;return ['l',tape+[k]]
   if free&known:continue
   assert not free&(free-1),'nonunit old row after sharing';v=first(free);tape.append(k|(v<<16))
   if pol:r|=free
   else:b|=free
  raise ValueError('open original leaf')
 t=search(root,*state(guard));assert stats['forks']+1==sum(stats[k] for k in ['literal_clashes','early_source_conflicts','ordinary_source_conflicts'])
 return t,dict(stats)
if __name__=='__main__':
 src=Path(sys.argv[1]);root,g=target(src);out=D/src.stem;out.mkdir(exist_ok=True);runs=[];best=None
 expected=json.loads((src.parent/'hinted-independent.json').read_bytes());assert sha(src.read_bytes())==expected['source_sha256'] and expected['guard']==g
 for threshold in map(int,sys.argv[2:]):
  start=time.monotonic();tree,stat=process(root,g,threshold);stat.update(threshold=threshold,seconds=round(time.monotonic()-start,5));runs.append(stat)
  print(src.stem,threshold,stat,flush=True)
  if best is None or stat['row_visits']<best[0]:
   best=stat['row_visits'],threshold;(out/'tree.json').write_text(json.dumps(tree,separators=(',',':'))+'\n')
  del tree;gc.collect()
 result=dict(source=str(src.name),original_source_sha256=sha(src.read_bytes()),original_formula_sha256=sha(frm.read_bytes()),original_row_visits=expected['rows'],original_leaves=expected['leaves'],original_splits=expected['splits'],guard=g,best_threshold=best[1],best_row_visits=best[0],tree_sha256=sha((out/'tree.json').read_bytes()),runs=runs)
 (out/'selection.json').write_text(json.dumps(result,indent=2)+'\n')
