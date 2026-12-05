"""Emit disjoint numeric entry-state proof blocks and ordinary Lean joins for a shared-unit tree."""
from dataclasses import dataclass
import hashlib,json,sys
from pathlib import Path
D=Path(__file__).resolve().parent;sha=lambda b:hashlib.sha256(b).hexdigest()
def number(ws):
 x=0
 for w in reversed(ws):x=(x<<25)|w
 return x
def additions(ws):
 r=b=0
 for w in ws:
  code=w%65536;mask=1<<(w>>16)
  if 38642<=code<43646 or code==43787:r|=mask
  else:b|=mask
 return r,b
@dataclass(slots=True)
class Boundary:
 tag:str
 state:tuple
 rows:int
 leaves:int
 body:str
 group:bool
def main(f,maxrows):
 d=Path(f);accepted=json.loads((d/'independent.json').read_bytes());raw=(d/'tree.json').read_bytes();assert sha(raw)==accepted['shared_tape_sha256']
 guard=accepted['signed_guard'];n=len(guard);title='F6Shared'+str(n);ns='Green17FastPropagation.F6.Shared.'+title
 def info(t):
  if t[0]=='x': return 0,1,f'(.clash {t[1]})'
  if t[0]=='l':return len(t[1]),1,f'(.leaf {len(t[1])} {number(t[1])})'
  tag,v,ws,y,b=t;u=info(y);w=info(b);a,z=additions(ws)
  return len(ws)+u[0]+w[0],u[1]+w[1],f'(.fork {len(ws)} {number(ws)} {a} {z} {v} '+u[2]+' '+w[2]+')'
 def state(s):return f'(⟨{s[0]}, {s[1]}⟩ : Marks)'
 groups=[];joins=[];states={}
 def path(t,tag,r,b):
  name=tag or 'root';st=(r,b);states[name]=st;rct,l,tree=info(t)
  if rct<=maxrows or t[0]!='b':
   text=f'private def tree_{name} : Tree := {tree}\n\ntheorem at_{name} : ExcludedState {state(st)} :=\n  exclude_state _ tree_{name} (by decide +kernel)\n'
   groups.append(Boundary(name,st,rct,l,text,True));return name
  _,v,ws,y,q=t;rd,bd=additions(ws);r|=rd;b|=bd
  yy=path(y,tag+'y',r|1<<v,b);bb=path(q,tag+'n',r,b|1<<v)
  code=f'theorem at_{name} : ExcludedState {state(st)} :=\n  join_states _ {len(ws)} {number(ws)} {rd} {bd} {v} {state(states[yy])} {state(states[bb])}\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) at_{yy} at_{bb}\n'
  joins.append(Boundary(name,st,rct,l,code,False));return name
 init=(sum(1<<(v-1) for v in guard if v>0),sum(1<<(-v-1) for v in guard if v<0))
 root=path(json.loads(raw),'',*init);assert root=='root'
 srct='['+', '.join(f"({abs(v)-1},{'true' if v>0 else 'false'})" for v in guard)+']'
 head='import F6SharedStages\nnamespace '+ns+'\nopen Green17FastPropagation Green17FastPropagation.F6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
 end='end '+ns+'\n';core='def guard : List Lit := '+srct+f'\n\ntheorem closed : Excluded guard :=\n  finish _ {state(init)} (by decide +kernel) at_root\n\n#print axioms closed\n'
 file=d/(title+'.lean');file.write_text(head+'\n'.join(p.body for p in groups+joins)+'\n'+core+end)
 # The representative kept alone is an exact closed original subcase, with its full proved entry state.
 sample=groups[0];(d/(title+'Front.lean')).write_text(head+sample.body+'\n#print axioms at_'+sample.tag+'\n'+end)
 result=dict(source_sha256=sha(file.read_bytes()),source_bytes=file.stat().st_size,guard=guard,original_tree_sha256=accepted['exact_postfix_sha256'],shared_tape_sha256=sha(raw),max_per_group=maxrows,groups=len(groups),explicit_joins=len(joins),sample=dict(tag=sample.tag,rows=sample.rows,leaves=sample.leaves,state=sample.state))
 (d/'lean-emission.json').write_text(json.dumps(result,indent=2)+'\n');print(title,result['source_bytes'],len(groups),len(joins),sample.tag,sample.rows,sample.leaves,flush=True)
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]))
