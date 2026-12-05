"""Decode the shipped Lean numerals and verify every incoming, outgoing and branch assignment bitmask."""
from pathlib import Path
import hashlib,json,re,sys
sha=lambda b:hashlib.sha256(b).hexdigest()
def unroll(n,k):
 out=[]
 for _ in range(n):out.append(k&((1<<25)-1));k>>=25
 assert k==0;return out
def delta(ws):
 r=b=0
 for w in ws:
  code=w%65536;bit=1<<(w>>16)
  if 38642<=code<43646 or code==43787:r|=bit
  else:b|=bit
 return r,b
for arg in sys.argv[1:]:
 f=Path(arg);d=f.parent;s=f.read_text();meta=json.loads((d/'independent.json').read_bytes());ref=json.loads((d/'tree.json').read_bytes());assert sha((d/'tree.json').read_bytes())==meta['shared_tape_sha256']
 match=re.search(r'^def guard : List Lit := (.*)$',s,re.M);g=[(int(a)+1)*(1 if b=='true' else -1) for a,b in re.findall(r'\(([0-9]+),(true|false)\)',match[1])]
 assert g==meta['signed_guard'];sr=sum(1<<(x-1) for x in g if x>0);sb=sum(1<<(-x-1) for x in g if x<0)
 bodypat=r'^theorem at_([yn]+|root) : ExcludedState \(⟨(\d+), (\d+)⟩ : Marks\) :=\n(.*?)(?=\n\n)'
 proof={tag:(int(r),int(b),expr.strip()) for tag,r,b,expr in re.findall(bodypat,s,re.M|re.S)}
 groups=dict(re.findall(r'^private def tree_([yn]+|root) : Tree := (.*)$',s,re.M))
 seen=set();joins=0;groupnodes=0
 def at(tag,r,b):
  global joins,groupnodes
  rr,bb,expr=proof[tag];assert (rr,bb)==(r,b);seen.add(tag)
  if tag in groups:
   groupnodes+=1;assert expr=='exclude_state _ tree_'+tag+' (by decide +kernel)';body=groups[tag]
   ts=re.findall(r'\.fork|\.leaf|\.clash|\(|\)|\d+',body);assert ''.join(ts)==''.join(body.split());it=iter(ts)
   def node():
    assert next(it)=='(';k=next(it)
    if k=='.clash':z=['x',int(next(it))]
    elif k=='.leaf':z=['l',unroll(int(next(it)),int(next(it)))]
    else:
     assert k=='.fork';n,w,red,blue,v=[int(next(it)) for _ in range(5)];units=unroll(n,w);assert delta(units)==(red,blue);z=['b',v,units,node(),node()]
    assert next(it)==')';return z
   tr=node();assert next(it,None) is None;return tr
  joins+=1
  p=re.fullmatch(r'join_states _ (\d+) (\d+) (\d+) (\d+) (\d+) \(⟨(\d+), (\d+)⟩ : Marks\) \(⟨(\d+), (\d+)⟩ : Marks\)\s+\(by decide \+kernel\) \(by decide \+kernel\) \(by decide \+kernel\) at_([yn]+) at_([yn]+)',expr);assert p,expr[:180]
  n,w,red,blue,v,yr,yb,nr,nb=map(int,p.groups()[:9]);units=unroll(n,w);assert delta(units)==(red,blue)
  root='' if tag=='root' else tag;assert p[10]==root+'y' and p[11]==root+'n'
  u,bb=r|red,b|blue;assert (yr,yb)==(u|(1<<v),bb) and (nr,nb)==(u,bb|(1<<v))
  return ['b',v,units,at(p[10],yr,yb),at(p[11],nr,nb)]
 tree=at('root',sr,sb);assert tree==ref and seen==set(proof)
 assert f'finish _ (⟨{sr}, {sb}⟩ : Marks) (by decide +kernel) at_root' in s
 assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)
 o=dict(verified=True,lean_source_sha256=sha(f.read_bytes()),lean_source_bytes=f.stat().st_size,guard=g,shared_tape_sha256=meta['shared_tape_sha256'],original_postfix_sha256=meta['exact_postfix_sha256'],geometry_rows=meta['original_rows'],source_conflicts=meta['source_contradictions'],forks=meta['forks'],separate_decision_groups=groupnodes,separate_kernel_joins=joins)
 (d/'lean-independent.json').write_text(json.dumps(o,indent=2)+'\n');print(f.name,groupnodes,joins,o['lean_source_bytes'],o['lean_source_sha256'],flush=True)
